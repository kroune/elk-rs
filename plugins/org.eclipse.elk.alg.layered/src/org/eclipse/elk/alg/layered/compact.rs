//! Compact implementation of the flat, geometry-only layered pipeline.
//!
//! Long-edge-heavy graphs can contain millions of dummy nodes. The generic
//! graph representation is intentionally flexible; this module keeps the same
//! algorithmic operations in integer-indexed arrays for the restricted feature
//! set used by direct-edge renderers.

use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering};

mod crossing;
mod placement;

use org_eclipse_elk_core::org::eclipse::elk::core::alg::i_layout_processor::ILayoutProcessor;
use org_eclipse_elk_core::org::eclipse::elk::core::math::kvector::KVector;
use org_eclipse_elk_core::org::eclipse::elk::core::options::alignment::Alignment;
use org_eclipse_elk_core::org::eclipse::elk::core::options::core_options::CoreOptions;
use org_eclipse_elk_core::org::eclipse::elk::core::options::direction::Direction;
use org_eclipse_elk_core::org::eclipse::elk::core::options::edge_routing::EdgeRouting;
use org_eclipse_elk_core::org::eclipse::elk::core::options::port_alignment::PortAlignment;
use org_eclipse_elk_core::org::eclipse::elk::core::options::port_constraints::PortConstraints;
use org_eclipse_elk_core::org::eclipse::elk::core::options::port_side::PortSide;
use org_eclipse_elk_core::org::eclipse::elk::core::options::size_options::SizeOptions;
use org_eclipse_elk_core::org::eclipse::elk::core::util::java_tim_sort::java_tim_sort;
use org_eclipse_elk_core::org::eclipse::elk::core::util::{IElkProgressMonitor, Random};
use org_eclipse_elk_graph::org::eclipse::elk::graph::ElkNodeRef;

use crate::org::eclipse::elk::alg::layered::graph::transform::OriginStore;
use crate::org::eclipse::elk::alg::layered::graph::{
    LGraph, LGraphRef, LMargin, LNodeRef, LPortRef, NodeType,
};
use crate::org::eclipse::elk::alg::layered::intermediate::loops::SelfLoopHolder;
use crate::org::eclipse::elk::alg::layered::intermediate::{
    LabelAndNodeSizeProcessor, SelfLoopPortRestorer, SelfLoopRouter,
};
use crate::org::eclipse::elk::alg::layered::options::{
    CrossingMinimizationStrategy, GraphProperties, GreedySwitchType, InLayerConstraint,
    InternalProperties, LayerConstraint, LayeredOptions, NodePlacementStrategy, OrderingStrategy,
    PortSortingStrategy,
};

#[doc(hidden)]
pub static COMPACT_LAYOUT_COUNT: AtomicUsize = AtomicUsize::new(0);

#[cfg(not(target_arch = "wasm32"))]
fn memory_hwm() -> String {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find(|line| line.starts_with("VmHWM:"))
                .map(str::to_owned)
        })
        .unwrap_or_default()
}

#[cfg(target_arch = "wasm32")]
fn memory_hwm() -> String {
    String::new()
}

trait Index {
    fn index(self) -> usize;
}

impl Index for usize {
    fn index(self) -> usize {
        self
    }
}

impl Index for u32 {
    fn index(self) -> usize {
        self as usize
    }
}

impl Index for u16 {
    fn index(self) -> usize {
        self as usize
    }
}

const SUPPORTED_REMAINING_PROCESSORS: &[&str] = &[
    "LayerConstraintPostprocessor",
    "LongEdgeSplitter",
    "PortListSorter",
    "InvertedPortProcessor",
    "PortSideProcessor",
    "LayerSweepCrossingMinimizer",
    "InLayerConstraintProcessor",
    "InnermostNodeMarginCalculator",
    "LabelAndNodeSizeProcessor",
    "LinearSegmentsNodePlacer",
    "LayerSizeAndGraphHeightCalculator",
    "PolylineEdgeRouter",
    "LongEdgeJoiner",
    "ReversedEdgeRestorer",
    "SelfLoopPortRestorer",
    "SelfLoopRouter",
    "SelfLoopPostProcessor",
    "EndLabelSorter",
    "GraphTransformer",
];

/// Returns whether compact layout either replaces the processor or executes it
/// afterward. Any additional configured stage selects the generic pipeline.
pub fn supports_remaining_processor(name: &str) -> bool {
    SUPPORTED_REMAINING_PROCESSORS
        .iter()
        .any(|supported| name.ends_with(supported))
}

fn pending_id_insert(index: u32) -> bool {
    POSITIONS_PENDING_IDS.with(|ids| {
        let mut ids = ids.borrow_mut();
        ids.get_or_insert_with(FxHashSet::default).insert(index)
    })
}

thread_local! {
    static POSITIONS_OUTPUT_NODES: RefCell<Option<FxHashMap<usize, u32>>> =
        const { RefCell::new(None) };
    static POSITIONS_OUTPUT_INDICES: RefCell<Option<FxHashMap<usize, u32>>> =
        const { RefCell::new(None) };
    static POSITIONS_RESULTS: RefCell<Vec<(u32, f64, f64)>> =
        const { RefCell::new(Vec::new()) };
    static POSITIONS_PENDING_IDS: RefCell<Option<FxHashSet<u32>>> =
        const { RefCell::new(None) };
    static POSITIONS_ROOT: RefCell<Option<ElkNodeRef>> = const { RefCell::new(None) };
    static POSITIONS_ORIGIN_STORE: RefCell<Option<std::rc::Rc<RefCell<OriginStore>>>> =
        const { RefCell::new(None) };
    static POSITIONS_MODEL_RELEASED: Cell<bool> = const { Cell::new(false) };
    static POSITIONS_COMPACT_COMPLETED: Cell<bool> = const { Cell::new(false) };
    static POSITIONS_COMPONENT_COMPACT: Cell<bool> = const { Cell::new(false) };
    static PENDING_POSITIONS: RefCell<Vec<(u32, LNodeRef)>> =
        const { RefCell::new(Vec::new()) };
    static DIRECT_POSITIONS: Cell<bool> = const { Cell::new(false) };
    static UNCONTAINED_EDGES: RefCell<Vec<org_eclipse_elk_graph::org::eclipse::elk::graph::ElkEdgeRef>> =
        const { RefCell::new(Vec::new()) };
}

#[doc(hidden)]
pub fn enable_positions_output() {
    POSITIONS_RESULTS.with(|results| results.borrow_mut().clear());
    POSITIONS_PENDING_IDS.with(|ids| *ids.borrow_mut() = None);
    PENDING_POSITIONS.with(|pending| pending.borrow_mut().clear());
    POSITIONS_MODEL_RELEASED.with(|released| released.set(false));
    POSITIONS_COMPACT_COMPLETED.with(|completed| completed.set(false));
    DIRECT_POSITIONS.with(|direct| direct.set(true));
}

pub fn positions_output_enabled() -> bool {
    DIRECT_POSITIONS.with(Cell::get)
}

pub fn positions_output_ready() -> bool {
    DIRECT_POSITIONS.with(Cell::get) && POSITIONS_COMPACT_COMPLETED.with(Cell::get)
}

pub fn positions_model_released() -> bool {
    POSITIONS_MODEL_RELEASED.with(Cell::get)
}

pub fn positions_output_completed() -> bool {
    POSITIONS_COMPACT_COMPLETED.with(Cell::get)
}

pub fn set_positions_component_compact(compact: bool) {
    POSITIONS_COMPONENT_COMPACT.with(|value| value.set(compact));
}

pub fn positions_component_compact() -> bool {
    POSITIONS_COMPONENT_COMPACT.with(Cell::get)
}

pub fn append_generic_positions(graph: &LGraphRef) -> bool {
    let mut nodes = graph.lock().layerless_nodes().clone();
    for layer in graph.lock().layers() {
        nodes.extend(layer.lock().nodes().iter().cloned());
    }
    let mut seen = FxHashSet::default();
    PENDING_POSITIONS.with(|pending| {
        let mut pending = pending.borrow_mut();
        for node in nodes {
            if node.lock().node_type() != NodeType::Normal {
                continue;
            }
            let pointer = std::sync::Arc::as_ptr(&node) as usize;
            if !seen.insert(pointer) {
                continue;
            }
            let index = POSITIONS_OUTPUT_NODES.with(|output| {
                output
                    .borrow()
                    .as_ref()
                    .and_then(|nodes| nodes.get(&pointer).copied())
            });
            if let Some(index) = index {
                if pending_id_insert(index) {
                    pending.push((index, node));
                }
            } else if matches!(
                node.lock().get_property(InternalProperties::ORIGIN),
                Some(crate::org::eclipse::elk::alg::layered::options::Origin::ElkNode(_))
            ) {
                POSITIONS_COMPACT_COMPLETED.with(|completed| completed.set(false));
                return false;
            }
        }
        true
    });
    POSITIONS_COMPACT_COMPLETED.with(|completed| completed.set(true));
    true
}

pub fn set_positions_output_indices(nodes: FxHashMap<usize, u32>) {
    POSITIONS_OUTPUT_INDICES.with(|output| *output.borrow_mut() = Some(nodes));
}

pub fn positions_output_index(node: &ElkNodeRef) -> Option<u32> {
    POSITIONS_OUTPUT_INDICES.with(|output| {
        output
            .borrow()
            .as_ref()
            .and_then(|nodes| nodes.get(&(std::rc::Rc::as_ptr(node) as usize)).copied())
    })
}

pub(crate) fn set_positions_output_nodes(nodes: FxHashMap<usize, u32>) {
    POSITIONS_OUTPUT_NODES.with(|output| *output.borrow_mut() = Some(nodes));
}

fn positions_output_nodes() -> FxHashMap<usize, u32> {
    POSITIONS_OUTPUT_NODES.with(|output| output.borrow().clone().unwrap_or_default())
}

pub fn set_positions_root(root: ElkNodeRef) {
    POSITIONS_ROOT.with(|output| *output.borrow_mut() = Some(root));
}

pub fn set_positions_origin_store(store: std::rc::Rc<RefCell<OriginStore>>) {
    POSITIONS_ORIGIN_STORE.with(|output| *output.borrow_mut() = Some(store));
}

pub fn take_positions_results() -> Option<Vec<(u32, f64, f64)>> {
    POSITIONS_RESULTS.with(|results| {
        let mut results = results.borrow_mut();
        (!results.is_empty()).then(|| std::mem::take(&mut *results))
    })
}

pub fn set_uncontained_edges(
    edges: Vec<org_eclipse_elk_graph::org::eclipse::elk::graph::ElkEdgeRef>,
) {
    UNCONTAINED_EDGES.with(|uncontained| *uncontained.borrow_mut() = edges);
}

pub fn clear_uncontained_edges() {
    UNCONTAINED_EDGES.with(|uncontained| uncontained.borrow_mut().clear());
}

pub fn apply_positions_output(graph: &LGraphRef) {
    let (mut offset, padding) = {
        let graph = graph.lock();
        (*graph.offset_ref(), graph.padding_ref().clone())
    };
    offset.x += padding.left;
    offset.y += padding.top;
    PENDING_POSITIONS.with(|pending| {
        let mut pending = pending.borrow_mut();
        POSITIONS_RESULTS.with(|results| {
            let mut results = results.borrow_mut();
            results.clear();
            results.extend(pending.iter().map(|(index, original_node)| {
                let position = *original_node.lock().shape().position_ref();
                (*index, position.x + offset.x, position.y + offset.y)
            }));
        });
        pending.clear();
    });
}

pub fn release_positions_model() {
    if DIRECT_POSITIONS.with(Cell::get) {
        POSITIONS_MODEL_RELEASED.with(|released| released.set(true));
    }
    if let Some(root) = POSITIONS_ROOT.with(|root| root.borrow_mut().take()) {
        let mut root = root.borrow_mut();
        root.children().clear();
        root.contained_edges().clear();
        root.ports().clear();
    }
    if let Some(store) = POSITIONS_ORIGIN_STORE.with(|store| store.borrow_mut().take()) {
        store.borrow_mut().clear_for_positions();
    }
}

pub fn finish_positions_layout() {
    clear_positions_state();
}

pub fn clear_positions_output() {
    POSITIONS_RESULTS.with(|results| results.borrow_mut().clear());
    clear_positions_state();
}

fn clear_positions_state() {
    DIRECT_POSITIONS.with(|direct| direct.set(false));
    POSITIONS_OUTPUT_NODES.with(|output| *output.borrow_mut() = None);
    POSITIONS_OUTPUT_INDICES.with(|output| *output.borrow_mut() = None);
    POSITIONS_ROOT.with(|root| *root.borrow_mut() = None);
    POSITIONS_ORIGIN_STORE.with(|store| *store.borrow_mut() = None);
    POSITIONS_MODEL_RELEASED.with(|released| released.set(false));
    POSITIONS_COMPACT_COMPLETED.with(|completed| completed.set(false));
    POSITIONS_PENDING_IDS.with(|ids| *ids.borrow_mut() = None);
    PENDING_POSITIONS.with(|pending| pending.borrow_mut().clear());
    clear_uncontained_edges();
}

/// Returns whether compact has already transferred positions directly to Elk nodes.
pub fn skip_postprocessors(_graph: &LGraphRef) -> bool {
    DIRECT_POSITIONS.with(Cell::get)
}

/// Processors whose post-P5 work must run after compact placement.
pub fn executes_after_compact(name: &str) -> bool {
    [
        "GraphTransformer",
        "ReversedEdgeRestorer",
        "SelfLoopPostProcessor",
    ]
    .iter()
    .any(|supported| name.ends_with(supported))
}

#[derive(Clone)]
struct CompactNode {
    original: u32,
    node_type: NodeType,
    layer: u32,
    size: KVector,
    position: KVector,
    alignment: Alignment,
    margin: LMargin,
}

#[derive(Clone)]
struct CompactPort {
    original: u32,
    owner: u32,
    side: PortSide,
    position: KVector,
    anchor: KVector,
    incoming_start: u32,
    incoming_end: u32,
    outgoing_start: u32,
    outgoing_end: u32,
}

#[derive(Clone, Copy)]
struct CompactEdge {
    source: u32,
    target: u32,
    priority: i32,
    thickness: f64,
}

#[derive(Clone, Copy)]
struct Chain {
    target: u32,
    priority: i32,
    thickness: f64,
    first_dummy: u32,
}

const AUX_INVERTED: u16 = 1 << 15;
const AUX_LAYER: u16 = !AUX_INVERTED;
const AUX_PACKED_LAYER_SHIFT: u32 = 23;
const AUX_PACKED_CHAIN_MASK: u32 = (1 << AUX_PACKED_LAYER_SHIFT) - 1;
const AUX_PACKED_INVERTED: u32 = 1 << 31;

#[derive(Clone, Copy, Default)]
struct AuxNode {
    chain: u32,
    scratch: i32,
}

/// Single-threaded Java LCG for compact's random-heavy sweeps. The final
/// state is written back to the shared ELK generator for later components.
enum CompactRandom {
    Real { state: u64, shared: Random },
    Shared(Random),
}

impl CompactRandom {
    fn new(random: Random) -> Self {
        match random.try_local_state() {
            Some(state) => Self::Real {
                state,
                shared: random,
            },
            None => Self::Shared(random),
        }
    }

    fn next(&mut self, bits: u32) -> u32 {
        match self {
            Self::Real { state, .. } => Random::next_with_state(state, bits),
            Self::Shared(_) => unreachable!("shared RNG methods are delegated directly"),
        }
    }

    fn next_long(&mut self) -> i64 {
        match self {
            Self::Real { .. } => {
                let high = self.next(32) as i32 as i64;
                let low = self.next(32) as i32 as i64;
                (high << 32).wrapping_add(low)
            }
            Self::Shared(random) => random.next_long(),
        }
    }

    fn next_boolean(&mut self) -> bool {
        match self {
            Self::Real { .. } => self.next(1) != 0,
            Self::Shared(random) => random.next_boolean(),
        }
    }

    fn next_float(&mut self) -> f64 {
        match self {
            Self::Real { .. } => {
                let raw = self.next(24);
                ((raw as f32) / ((1u32 << 24) as f32)) as f64
            }
            Self::Shared(random) => random.next_float(),
        }
    }

    fn next_double(&mut self) -> f64 {
        match self {
            Self::Real { .. } => {
                let high = self.next(26) as u64;
                let low = self.next(27) as u64;
                ((high << 27) + low) as f64 / ((1u64 << 53) as f64)
            }
            Self::Shared(random) => random.next_double(),
        }
    }

    fn set_seed(&mut self, seed: u64) {
        match self {
            Self::Real { state, shared } => {
                shared.set_seed(seed);
                *state = shared
                    .try_local_state()
                    .expect("real compact RNG must remain unmocked");
            }
            Self::Shared(random) => random.set_seed(seed),
        }
    }

    fn sync(&mut self) {
        if let Self::Real { state, shared } = self {
            shared.set_local_state(*state);
        }
    }
}

enum IdList<'a> {
    Slice(&'a [u32]),
    Pair(u32, u32),
    One(u32),
    Empty,
}

enum IdListIter<'a> {
    Slice(std::slice::Iter<'a, u32>),
    Pair([u32; 2], usize),
    One(Option<u32>),
    Empty,
}

impl<'a> IdList<'a> {
    fn len(&self) -> usize {
        match self {
            IdList::Slice(values) => values.len(),
            IdList::Pair(_, _) => 2,
            IdList::One(_) => 1,
            IdList::Empty => 0,
        }
    }

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn get(&self, index: usize) -> Option<u32> {
        match self {
            IdList::Slice(values) => values.get(index).copied(),
            IdList::Pair(first, second) => match index {
                0 => Some(*first),
                1 => Some(*second),
                _ => None,
            },
            IdList::One(value) => (index == 0).then_some(*value),
            IdList::Empty => None,
        }
    }

    fn iter(&self) -> IdListIter<'a> {
        match self {
            IdList::Slice(values) => IdListIter::Slice(values.iter()),
            IdList::Pair(first, second) => IdListIter::Pair([*first, *second], 0),
            IdList::One(value) => IdListIter::One(Some(*value)),
            IdList::Empty => IdListIter::Empty,
        }
    }

    fn to_vec(&self) -> Vec<u32> {
        self.iter().collect()
    }

    fn contains(&self, value: &u32) -> bool {
        self.iter().any(|candidate| candidate == *value)
    }
}

impl<'a> IntoIterator for IdList<'a> {
    type Item = u32;
    type IntoIter = IdListIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl DoubleEndedIterator for IdListIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        match self {
            IdListIter::Slice(values) => values.next_back().copied(),
            IdListIter::Pair(values, state) => {
                if *state & 2 == 0 {
                    *state |= 2;
                    Some(values[1])
                } else if *state & 1 == 0 {
                    *state |= 1;
                    Some(values[0])
                } else {
                    None
                }
            }
            IdListIter::One(value) => value.take(),
            IdListIter::Empty => None,
        }
    }
}

impl Iterator for IdListIter<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            IdListIter::Slice(values) => values.next().copied(),
            IdListIter::Pair(values, state) => {
                if *state & 1 == 0 {
                    *state |= 1;
                    Some(values[0])
                } else if *state & 2 == 0 {
                    *state |= 2;
                    Some(values[1])
                } else {
                    None
                }
            }
            IdListIter::One(value) => value.take(),
            IdListIter::Empty => None,
        }
    }
}

struct CompactGraph {
    nodes: Vec<CompactNode>,
    ports: Vec<CompactPort>,
    original_nodes: Vec<Option<LNodeRef>>,
    original_ports: Vec<Option<LPortRef>>,
    position_indices: Vec<u32>,
    edges: Vec<CompactEdge>,
    node_port_offsets: Vec<u32>,
    node_port_ids: Vec<u32>,
    port_in_edges: Vec<u32>,
    port_out_edges: Vec<u32>,
    aux_nodes: Vec<AuxNode>,
    aux_positions: Vec<f64>,
    aux_deflection: Vec<u32>,
    chains: Vec<Chain>,
    dummy_port_base: usize,
    restored_port_slots: FxHashMap<u32, u32>,
    next_direct: Vec<u32>,
    previous_direct: Vec<u32>,
    aux_layers: Vec<u16>,
    packed_aux: bool,
    layers: Vec<Vec<u32>>,
    random: CompactRandom,
    thoroughness: i32,
}

/// Returns whether the restricted compact implementation covers every feature
/// of the current graph. A negative answer always selects the generic pipeline.
pub fn is_supported(graph: &mut LGraph) -> bool {
    let graph_properties = graph
        .get_property(InternalProperties::GRAPH_PROPERTIES)
        .unwrap_or_default();
    if std::env::var_os("ELK_DISABLE_COMPACT_LAYOUT").is_some()
        || graph_properties.iter().any(|property| {
            !matches!(
                property,
                GraphProperties::Hyperedges | GraphProperties::SelfLoops
            )
        })
        || graph.parent_node().is_some()
        || !graph.layerless_nodes().is_empty()
        || graph.get_property(CoreOptions::DIRECTION) != Some(Direction::Down)
        || graph.get_property(CoreOptions::EDGE_ROUTING) != Some(EdgeRouting::None)
        || graph.get_property(LayeredOptions::NODE_PLACEMENT_STRATEGY)
            != Some(NodePlacementStrategy::LinearSegments)
        || graph.get_property(LayeredOptions::CROSSING_MINIMIZATION_STRATEGY)
            != Some(CrossingMinimizationStrategy::LayerSweep)
        || graph
            .get_property(LayeredOptions::CROSSING_MINIMIZATION_FORCE_NODE_MODEL_ORDER)
            .unwrap_or(false)
        || graph
            .get_property(LayeredOptions::CONSIDER_MODEL_ORDER_STRATEGY)
            .unwrap_or(OrderingStrategy::None)
            != OrderingStrategy::None
        || graph
            .get_property(LayeredOptions::CONSIDER_MODEL_ORDER_PORT_MODEL_ORDER)
            .unwrap_or(false)
        || graph
            .get_property(LayeredOptions::CONSIDER_MODEL_ORDER_CROSSING_COUNTER_NODE_INFLUENCE)
            .unwrap_or(0.0)
            != 0.0
        || graph
            .get_property(LayeredOptions::CONSIDER_MODEL_ORDER_CROSSING_COUNTER_PORT_INFLUENCE)
            .unwrap_or(0.0)
            != 0.0
        || graph
            .get_property(LayeredOptions::FEEDBACK_EDGES)
            .unwrap_or(false)
        || graph
            .get_property(LayeredOptions::PORT_SORTING_STRATEGY)
            .unwrap_or(PortSortingStrategy::InputOrder)
            != PortSortingStrategy::InputOrder
        || graph
            .get_property(InternalProperties::IN_LAYER_SUCCESSOR_CONSTRAINTS_BETWEEN_NON_DUMMIES)
            .unwrap_or(false)
        || graph.get_property(CoreOptions::PORT_ALIGNMENT_DEFAULT)
            != Some(PortAlignment::Distributed)
        || !graph
            .get_property(CoreOptions::NODE_SIZE_CONSTRAINTS)
            .unwrap_or_default()
            .is_empty()
        || graph
            .get_property(CoreOptions::NODE_SIZE_OPTIONS)
            .unwrap_or_default()
            .iter()
            .any(|option| {
                matches!(
                    option,
                    SizeOptions::ComputePadding
                        | SizeOptions::UniformPortSpacing
                        | SizeOptions::PortsOverhang
                )
            })
        || graph
            .get_property(CoreOptions::PORT_ALIGNMENT_EAST)
            .is_some_and(|alignment| alignment != PortAlignment::Distributed)
        || graph
            .get_property(CoreOptions::PORT_ALIGNMENT_WEST)
            .is_some_and(|alignment| alignment != PortAlignment::Distributed)
        || graph.layers().len() < 2
    {
        return false;
    }

    for layer in graph.layers() {
        for node in layer.lock().nodes() {
            let mut node_guard = node.lock();
            if node_guard.node_type() != NodeType::Normal
                || node_guard.nested_graph().is_some()
                || node_guard
                    .shape()
                    .graph_element()
                    .properties()
                    .has_property(CoreOptions::SPACING_INDIVIDUAL)
                || !node_guard.labels().is_empty()
                || node_guard.margin().top != 0.0
                || node_guard.margin().right != 0.0
                || node_guard.margin().bottom != 0.0
                || node_guard.margin().left != 0.0
                || node_guard
                    .get_property(LayeredOptions::LAYERING_LAYER_CONSTRAINT)
                    .unwrap_or(LayerConstraint::None)
                    != LayerConstraint::None
                || node_guard
                    .get_property(LayeredOptions::LAYERING_LAYER_CHOICE_CONSTRAINT)
                    .is_some()
                || node_guard
                    .get_property(InternalProperties::IN_LAYER_CONSTRAINT)
                    .unwrap_or(InLayerConstraint::None)
                    != InLayerConstraint::None
            {
                return false;
            }
            let constraints = node_guard
                .get_property(LayeredOptions::PORT_CONSTRAINTS)
                .unwrap_or(PortConstraints::Undefined);
            if constraints.is_side_fixed() {
                return false;
            }
            for port in node_guard.ports() {
                let mut port_guard = port.lock();
                if !matches!(
                    port_guard.side(),
                    PortSide::Undefined | PortSide::East | PortSide::West
                ) || !port_guard.labels().is_empty()
                    || port_guard.shape().size_ref().x != 0.0
                    || port_guard.shape().size_ref().y != 0.0
                    || port_guard.anchor_ref().x != 0.0
                    || port_guard.anchor_ref().y != 0.0
                    || port_guard.margin().top != 0.0
                    || port_guard.margin().right != 0.0
                    || port_guard.margin().bottom != 0.0
                    || port_guard.margin().left != 0.0
                    || (!port_guard.incoming_edges().is_empty()
                        && !port_guard.outgoing_edges().is_empty())
                {
                    return false;
                }
                for edge in port_guard
                    .incoming_edges()
                    .iter()
                    .chain(port_guard.outgoing_edges())
                {
                    let edge_guard = edge.lock();
                    if !edge_guard.labels().is_empty()
                        || !edge_guard.bend_points_ref().is_empty()
                        || edge_guard
                            .get_property(CoreOptions::EDGE_THICKNESS)
                            .unwrap_or(1.0)
                            != 1.0
                    {
                        return false;
                    }
                }
            }
        }
    }
    let original_nodes: usize = graph
        .layers()
        .iter()
        .map(|layer| layer.lock().nodes().len())
        .sum();
    let activation = graph
        .get_property(LayeredOptions::CROSSING_MINIMIZATION_GREEDY_SWITCH_ACTIVATION_THRESHOLD)
        .unwrap_or(40);
    let greedy_switch = graph
        .get_property(LayeredOptions::CROSSING_MINIMIZATION_GREEDY_SWITCH_TYPE)
        .unwrap_or(GreedySwitchType::Off);
    if greedy_switch != GreedySwitchType::Off
        && (activation == 0 || activation > original_nodes as i32)
    {
        return false;
    }
    true
}

pub fn layout(graph: &mut LGraph, monitor: &mut dyn IElkProgressMonitor) -> bool {
    COMPACT_LAYOUT_COUNT.fetch_add(1, Ordering::Relaxed);
    let has_self_loops = graph
        .get_property(InternalProperties::GRAPH_PROPERTIES)
        .unwrap_or_default()
        .contains(&GraphProperties::SelfLoops);
    monitor.begin("Compact layered layout", 5.0);
    let trace = org_eclipse_elk_core::org::eclipse::elk::core::util::elk_trace::ElkTrace::global()
        .phase_timing;
    let mut step = trace.then(std::time::Instant::now);
    let mut compact = CompactGraph::build(graph);
    if positions_output_enabled() {
        compact.drop_non_self_edges_for_positions();
        release_positions_model();
    }
    let auxiliary_nodes = compact
        .edges
        .iter()
        .map(|edge| {
            let source_layer = compact.layer_of(compact.port_owner_of(edge.source as usize));
            let target_layer = compact.layer_of(compact.port_owner_of(edge.target as usize));
            target_layer.saturating_sub(source_layer + 1) as usize
        })
        .sum::<usize>();
    // Inverted-port processing splits incoming edges on east ports and
    // outgoing edges on west ports. Compute that count exactly so the large
    // aux arrays never need a doubling reallocation or unused spare capacity.
    let inverted_splits = (0..compact.ports.len())
        .map(|port_index| {
            let port = compact.ports[port_index].clone();
            let incoming = port.incoming_end - port.incoming_start;
            let outgoing = port.outgoing_end - port.outgoing_start;
            if outgoing > incoming {
                compact
                    .incoming(port_index as u32)
                    .iter()
                    .filter(|&edge| {
                        let source = compact.edge(edge as usize).source;
                        compact.port_owner_of(source as usize) != port.owner
                    })
                    .count()
            } else {
                compact
                    .outgoing(port_index as u32)
                    .iter()
                    .filter(|&edge| {
                        let target = compact.edge(edge as usize).target;
                        compact.port_owner_of(target as usize) != port.owner
                    })
                    .count()
            }
        })
        .sum::<usize>();
    compact.reserve_aux(auxiliary_nodes.saturating_add(inverted_splits));
    if trace {
        eprintln!(
            "compact_initial nodes={} ports={} edges={} layers={} auxiliary_nodes={auxiliary_nodes} aux_size={} {}",
            compact.nodes.len(),
            compact.ports.len(),
            compact.edges.len(),
            compact.layers.len(),
            std::mem::size_of::<AuxNode>(),
            memory_hwm()
        );
    }
    if monitor.is_canceled() {
        compact.random.sync();
        monitor.done();
        return false;
    }
    compact.split_long_edges();
    if trace {
        eprintln!(
            "compact_build_ms: {} nodes={} ports={} edges={} {}",
            step.unwrap().elapsed().as_millis(),
            compact.nodes.len(),
            compact.ports.len(),
            compact.edges.len(),
            memory_hwm()
        );
    }
    if monitor.is_canceled() {
        compact.random.sync();
        monitor.done();
        return false;
    }
    compact.assign_port_sides();
    compact.process_inverted_ports();
    step = trace.then(std::time::Instant::now);
    compact.sort_ports();
    if trace {
        eprintln!(
            "compact_sort_ports_ms: {}",
            step.unwrap().elapsed().as_millis()
        );
    }
    compact.drop_non_self_originals_for_positions(graph, has_self_loops);
    if monitor.is_canceled() {
        compact.random.sync();
        monitor.done();
        return false;
    }
    step = trace.then(std::time::Instant::now);
    compact.minimize_crossings();
    if trace {
        eprintln!(
            "compact_crossing_ms: {} {}",
            step.unwrap().elapsed().as_millis(),
            memory_hwm()
        );
    }
    if monitor.is_canceled() {
        compact.random.sync();
        monitor.done();
        return false;
    }
    if has_self_loops {
        compact.transfer_order(graph);
        let mut restorer_monitor = monitor.sub_task(1.0);
        SelfLoopPortRestorer.process(graph, restorer_monitor.as_mut());
        let mut sizing_monitor = monitor.sub_task(1.0);
        LabelAndNodeSizeProcessor.process(graph, sizing_monitor.as_mut());
        let mut router_monitor = monitor.sub_task(1.0);
        SelfLoopRouter.process(graph, router_monitor.as_mut());
        compact.synchronize_original_features();
        compact.drop_original_ports_for_positions(graph);
    }
    step = trace.then(std::time::Instant::now);
    compact.place_nodes(graph);
    if trace {
        eprintln!(
            "compact_placement_ms: {} {}",
            step.unwrap().elapsed().as_millis(),
            memory_hwm()
        );
    }
    step = trace.then(std::time::Instant::now);
    compact.transfer(graph);
    compact.clear_originals_for_positions(graph);
    if trace {
        eprintln!(
            "compact_transfer_ms: {}",
            step.unwrap().elapsed().as_millis()
        );
    }
    // Once placement starts, finish and transfer it even if cancellation was
    // requested; the caller observes cancellation before the next processor.
    compact.random.sync();
    monitor.done();
    true
}

impl CompactGraph {
    fn drop_non_self_edges_for_positions(&mut self) {
        for node in self.original_nodes.iter().flatten() {
            let node = node.lock();
            for port in node.ports() {
                let mut port = port.lock();
                port.incoming_edges_mut().retain(|edge| {
                    let edge = edge.lock();
                    edge.source_node_ptr_cached() == edge.target_node_ptr_cached()
                });
                port.outgoing_edges_mut().retain(|edge| {
                    let edge = edge.lock();
                    edge.source_node_ptr_cached() == edge.target_node_ptr_cached()
                });
            }
        }
    }

    fn push_incoming(&mut self, port: u32, edge: u32) {
        let start = self.port_in_edges.len() as u32;
        let port = &mut self.ports[port as usize];
        if port.incoming_start == port.incoming_end {
            port.incoming_start = start;
            port.incoming_end = start;
        }
        self.port_in_edges.push(edge);
        port.incoming_end += 1;
    }

    fn push_outgoing(&mut self, port: u32, edge: u32) {
        let start = self.port_out_edges.len() as u32;
        let port = &mut self.ports[port as usize];
        if port.outgoing_start == port.outgoing_end {
            port.outgoing_start = start;
            port.outgoing_end = start;
        }
        self.port_out_edges.push(edge);
        port.outgoing_end += 1;
    }

    fn replace_incoming(&mut self, port: u32, index: usize, new_edge: u32) {
        let slot = self
            .original_port_slot(port)
            .expect("original incoming port outside the port arena");
        let port = &self.ports[slot];
        let start = port.incoming_start as usize;
        let end = port.incoming_end as usize;
        self.port_in_edges
            .copy_within(start + index + 1..end, start + index);
        self.port_in_edges[end - 1] = new_edge;
    }

    fn node_count(&self) -> usize {
        self.nodes.len() + self.aux_nodes.len()
    }

    fn port_count(&self) -> usize {
        self.dummy_port_base + self.aux_nodes.len() * 2 + self.restored_port_slots.len()
    }

    fn is_aux_node(&self, node: impl Index) -> bool {
        node.index() >= self.nodes.len()
    }

    fn node_type_of(&self, node: impl Index) -> NodeType {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].node_type
        } else {
            NodeType::LongEdge
        }
    }

    fn layer_of(&self, node: impl Index) -> u32 {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].layer
        } else {
            self.aux_layer(node - self.nodes.len())
        }
    }

    fn chain_of(&self, dummy: impl Index) -> u32 {
        let chain = self.aux_nodes[dummy.index()].chain;
        if self.packed_aux {
            chain & AUX_PACKED_CHAIN_MASK
        } else {
            chain
        }
    }

    fn aux_inverted(&self, dummy: impl Index) -> bool {
        let dummy = dummy.index();
        if self.packed_aux {
            self.aux_nodes[dummy].chain & AUX_PACKED_INVERTED != 0
        } else {
            self.aux_layers[dummy] & AUX_INVERTED != 0
        }
    }

    fn size_of(&self, node: impl Index) -> KVector {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].size
        } else {
            let dummy = node - self.nodes.len();
            KVector::with_values(
                0.0,
                if self.aux_inverted(dummy) {
                    0.0
                } else {
                    self.chains[self.chain_of(dummy) as usize].thickness
                },
            )
        }
    }

    fn position_y_of(&self, node: impl Index) -> f64 {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].position.y
        } else {
            self.aux_positions
                .get(node - self.nodes.len())
                .copied()
                .unwrap_or(0.0)
        }
    }

    fn height_of(&self, node: impl Index) -> f64 {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].size.y
        } else {
            let dummy = node - self.nodes.len();
            if self.aux_inverted(dummy) {
                0.0
            } else {
                self.chains[self.chain_of(dummy) as usize].thickness
            }
        }
    }

    fn margin_top_of(&self, node: impl Index) -> f64 {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].margin.top
        } else {
            0.0
        }
    }

    fn margin_bottom_of(&self, node: impl Index) -> f64 {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].margin.bottom
        } else {
            0.0
        }
    }

    fn margin_of(&self, node: impl Index) -> LMargin {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].margin.clone()
        } else {
            LMargin::new()
        }
    }

    fn alignment_of(&self, node: impl Index) -> Alignment {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].alignment
        } else {
            Alignment::Automatic
        }
    }

    fn node(&self, node: impl Index) -> CompactNode {
        let node = node.index();
        if node < self.nodes.len() {
            return self.nodes[node].clone();
        }
        let dummy = node - self.nodes.len();
        let chain = self.chains[self.chain_of(dummy) as usize];
        CompactNode {
            original: u32::MAX,
            node_type: NodeType::LongEdge,
            layer: self.aux_layer(dummy),
            size: KVector::with_values(
                0.0,
                if self.aux_inverted(dummy) {
                    0.0
                } else {
                    chain.thickness
                },
            ),
            position: KVector::with_values(
                0.0,
                self.aux_positions.get(dummy).copied().unwrap_or(0.0),
            ),
            alignment: Alignment::Automatic,
            margin: LMargin::new(),
        }
    }

    fn set_next(&mut self, from: usize, to: u32) {
        if from != u32::MAX as usize {
            self.next_direct[from] = to;
        }
    }

    fn set_previous(&mut self, from: usize, to: u32) {
        if from != u32::MAX as usize {
            self.previous_direct[from] = to;
        }
    }

    fn next_dummy(&self, dummy: impl Index) -> u32 {
        self.next_direct[dummy.index()]
    }

    fn previous_dummy(&self, dummy: impl Index) -> u32 {
        self.previous_direct[dummy.index()]
    }

    fn dummy_source(&self, dummy: impl Index) -> u32 {
        let dummy = dummy.index();
        let previous = self.previous_dummy(dummy);
        if previous == u32::MAX {
            self.edges[self.chain_of(dummy) as usize].source
        } else {
            (self.dummy_port_base + previous as usize * 2 + 1) as u32
        }
    }

    fn dummy_target(&self, dummy: impl Index) -> u32 {
        let dummy = dummy.index();
        let next = self.next_dummy(dummy);
        if next == u32::MAX {
            self.chains[self.chain_of(dummy) as usize].target
        } else {
            (self.dummy_port_base + next as usize * 2) as u32
        }
    }

    fn aux_layer(&self, dummy: impl Index) -> u32 {
        let dummy = dummy.index();
        if self.packed_aux {
            (self.aux_nodes[dummy].chain >> AUX_PACKED_LAYER_SHIFT) & 0xff
        } else {
            (self.aux_layers[dummy] & AUX_LAYER) as u32
        }
    }

    fn prepare_aux_positions(&mut self) {
        if self.aux_positions.len() != self.aux_nodes.len() {
            self.aux_positions.reserve_exact(self.aux_nodes.len());
            self.aux_positions.resize(self.aux_nodes.len(), 0.0);
        }
        if self.aux_deflection.len() != self.aux_nodes.len() {
            self.aux_deflection.reserve_exact(self.aux_nodes.len());
            self.aux_deflection.resize(self.aux_nodes.len(), 0);
        }
    }

    fn node_position_y_mut(&mut self, node: impl Index) -> &mut f64 {
        let node = node.index();
        if node < self.nodes.len() {
            &mut self.nodes[node].position.y
        } else {
            &mut self.aux_positions[node - self.nodes.len()]
        }
    }

    fn set_node_x(&mut self, node: impl Index, value: f64) {
        let node = node.index();
        if node < self.nodes.len() {
            self.nodes[node].position.x = value;
        }
    }

    fn original_port_slot(&self, port: impl Index) -> Option<usize> {
        let port = port.index();
        if port < self.dummy_port_base {
            Some(port)
        } else if port < self.dummy_port_base + self.aux_nodes.len() * 2 {
            None
        } else {
            self.restored_port_slots
                .get(&(port as u32))
                .map(|slot| *slot as usize)
        }
    }

    fn port_side_of(&self, port: impl Index) -> PortSide {
        let port = port.index();
        if let Some(slot) = self.original_port_slot(port) {
            self.ports[slot].side
        } else if (port - self.dummy_port_base).is_multiple_of(2) {
            PortSide::West
        } else {
            PortSide::East
        }
    }

    fn port_owner_of(&self, port: impl Index) -> u32 {
        let port = port.index();
        if let Some(slot) = self.original_port_slot(port) {
            self.ports[slot].owner
        } else {
            (self.nodes.len() + (port - self.dummy_port_base) / 2) as u32
        }
    }

    fn port(&self, port: impl Index) -> CompactPort {
        let port = port.index();
        if let Some(slot) = self.original_port_slot(port as u32) {
            return self.ports[slot].clone();
        }
        let dummy = (port - self.dummy_port_base) / 2;
        let input = (port - self.dummy_port_base).is_multiple_of(2);
        CompactPort {
            original: u32::MAX,
            owner: (self.nodes.len() + dummy) as u32,
            side: if input {
                PortSide::West
            } else {
                PortSide::East
            },
            position: KVector::new(),
            anchor: KVector::new(),
            incoming_start: 0,
            incoming_end: 0,
            outgoing_start: 0,
            outgoing_end: 0,
        }
    }

    fn port_position_mut(&mut self, port: impl Index) -> &mut KVector {
        let port = port.index();
        let slot = self
            .original_port_slot(port as u32)
            .expect("dummy ports have fixed zero positions");
        &mut self.ports[slot].position
    }

    fn edge(&self, edge: impl Index) -> CompactEdge {
        let edge = edge.index();
        if edge < self.edges.len() {
            return self.edges[edge];
        }
        let dummy = edge - self.edges.len();
        let chain = self.chains[self.chain_of(dummy) as usize];
        CompactEdge {
            source: (self.dummy_port_base + dummy * 2 + 1) as u32,
            target: self.dummy_target(dummy),
            priority: chain.priority,
            thickness: chain.thickness,
        }
    }

    fn set_edge_target(&mut self, edge: impl Index, target: u32) {
        let edge = edge.index();
        if edge < self.edges.len() {
            self.edges[edge].target = target;
        }
    }

    fn incoming(&self, port: u32) -> IdList<'_> {
        if let Some(slot) = self.original_port_slot(port) {
            let port = &self.ports[slot];
            return IdList::Slice(
                &self.port_in_edges[port.incoming_start as usize..port.incoming_end as usize],
            );
        }
        let dummy = (port - self.dummy_port_base as u32) / 2;
        if !(port - self.dummy_port_base as u32).is_multiple_of(2) {
            return IdList::Empty;
        }
        if self.previous_dummy(dummy as usize) == u32::MAX {
            IdList::One(self.chain_of(dummy as usize))
        } else {
            IdList::One(self.edges.len() as u32 + self.previous_dummy(dummy as usize))
        }
    }

    fn outgoing(&self, port: u32) -> IdList<'_> {
        if let Some(slot) = self.original_port_slot(port) {
            let port = &self.ports[slot];
            return IdList::Slice(
                &self.port_out_edges[port.outgoing_start as usize..port.outgoing_end as usize],
            );
        }
        let dummy = (port - self.dummy_port_base as u32) / 2;
        if (port - self.dummy_port_base as u32).is_multiple_of(2) {
            IdList::Empty
        } else {
            IdList::One(self.edges.len() as u32 + dummy)
        }
    }

    fn ports_of(&self, node: impl Index) -> IdList<'_> {
        let node = node.index();
        if node < self.nodes.len() {
            return IdList::Slice(
                &self.node_port_ids[self.node_port_offsets[node] as usize
                    ..self.node_port_offsets[node + 1] as usize],
            );
        }
        let dummy = node - self.nodes.len();
        IdList::Pair(
            (self.dummy_port_base + dummy * 2 + 1) as u32,
            (self.dummy_port_base + dummy * 2) as u32,
        )
    }

    fn ports_of_mut(&mut self, node: impl Index) -> &mut [u32] {
        let node = node.index();
        assert!(
            node < self.nodes.len(),
            "dummy ports are implicit and immutable"
        );
        &mut self.node_port_ids
            [self.node_port_offsets[node] as usize..self.node_port_offsets[node + 1] as usize]
    }

    fn build(graph: &mut LGraph) -> Self {
        let mut compact = CompactGraph {
            nodes: Vec::new(),
            ports: Vec::new(),
            original_nodes: Vec::new(),
            original_ports: Vec::new(),
            position_indices: Vec::new(),
            edges: Vec::new(),
            node_port_offsets: vec![0],
            node_port_ids: Vec::new(),
            port_in_edges: Vec::new(),
            port_out_edges: Vec::new(),
            aux_nodes: Vec::new(),
            aux_positions: Vec::new(),
            aux_deflection: Vec::new(),
            chains: Vec::new(),
            dummy_port_base: 0,
            restored_port_slots: FxHashMap::default(),
            next_direct: Vec::new(),
            previous_direct: Vec::new(),
            aux_layers: Vec::new(),
            packed_aux: false,
            layers: Vec::new(),
            random: CompactRandom::new(
                graph
                    .get_property(InternalProperties::RANDOM)
                    .unwrap_or_default(),
            ),
            thoroughness: graph
                .get_property(LayeredOptions::THOROUGHNESS)
                .unwrap_or(1),
        };
        let mut port_map = FxHashMap::default();
        let mut edge_map = FxHashMap::default();
        let layers = graph.layers().clone();
        let output_nodes = if DIRECT_POSITIONS.with(Cell::get) {
            positions_output_nodes()
        } else {
            FxHashMap::default()
        };
        for (layer_index, layer) in layers.iter().enumerate() {
            let nodes = layer.lock().nodes().clone();
            compact.layers.push(Vec::with_capacity(nodes.len()));
            for node in nodes {
                let node_index = compact.nodes.len() as u32;
                compact.layers[layer_index].push(node_index);
                let mut node_guard = node.lock();
                if let Some(output_index) =
                    output_nodes.get(&(std::sync::Arc::as_ptr(&node) as usize))
                {
                    compact.position_indices.push(*output_index);
                }
                compact.original_nodes.push(Some(node.clone()));
                compact.nodes.push(CompactNode {
                    original: (compact.original_nodes.len() - 1) as u32,
                    node_type: NodeType::Normal,
                    layer: layer_index as u32,
                    size: *node_guard.shape().size_ref(),
                    position: *node_guard.shape().position_ref(),
                    alignment: node_guard
                        .get_property(LayeredOptions::ALIGNMENT)
                        .unwrap_or(Alignment::Center),
                    margin: node_guard.margin().clone(),
                });
                compact.node_port_ids.reserve(node_guard.ports().len());
                for port in node_guard.ports() {
                    let port_index = compact.ports.len() as u32;
                    port_map.insert(std::sync::Arc::as_ptr(port) as usize, port_index);
                    compact.node_port_ids.push(port_index);
                    let mut port_guard = port.lock();
                    compact.original_ports.push(Some(port.clone()));
                    compact.ports.push(CompactPort {
                        original: (compact.original_ports.len() - 1) as u32,
                        owner: node_index,
                        side: PortSide::Undefined,
                        position: *port_guard.shape().position_ref(),
                        anchor: *port_guard.anchor_ref(),
                        incoming_start: 0,
                        incoming_end: 0,
                        outgoing_start: 0,
                        outgoing_end: 0,
                    });
                }
                compact
                    .node_port_offsets
                    .push(compact.node_port_ids.len() as u32);
            }
        }

        // Create edges in the generic importer's order and then reconstruct each
        // incoming list in its original order as well.
        for layer in &layers {
            for node in layer.lock().nodes() {
                for port in node.lock().ports() {
                    let source = port_map[&(std::sync::Arc::as_ptr(port) as usize)];
                    let outgoing = port.lock().outgoing_edges().clone();
                    for edge in outgoing {
                        let edge_index = compact.edges.len() as u32;
                        edge_map.insert(std::sync::Arc::as_ptr(&edge) as usize, edge_index);
                        let (target_port, priority, thickness) = {
                            let edge_guard = edge.lock();
                            (
                                edge_guard.target(),
                                edge_guard
                                    .get_property(LayeredOptions::PRIORITY_STRAIGHTNESS)
                                    .unwrap_or(0),
                                edge_guard
                                    .get_property(CoreOptions::EDGE_THICKNESS)
                                    .unwrap_or(1.0),
                            )
                        };
                        let target = target_port
                            .and_then(|target| {
                                port_map
                                    .get(&(std::sync::Arc::as_ptr(&target) as usize))
                                    .copied()
                            })
                            .expect("compact graph endpoint outside the layered graph");
                        compact.edges.push(CompactEdge {
                            source,
                            target,
                            priority,
                            thickness,
                        });
                        compact.chains.push(Chain {
                            target,
                            priority,
                            thickness,
                            first_dummy: u32::MAX,
                        });
                        compact.push_outgoing(source, edge_index);
                    }
                }
            }
        }
        for layer in &layers {
            for node in layer.lock().nodes() {
                for port in node.lock().ports() {
                    let target = port_map[&(std::sync::Arc::as_ptr(port) as usize)];
                    let incoming = port.lock().incoming_edges().clone();
                    for edge in incoming {
                        let edge_index = edge_map[&(std::sync::Arc::as_ptr(&edge) as usize)];
                        compact.push_incoming(target, edge_index);
                    }
                }
            }
        }
        compact.dummy_port_base = compact.ports.len();
        compact
    }

    fn push_aux_node(&mut self, chain_index: u32, target_layer: usize, thickness: f64) -> u32 {
        let dummy = self.aux_nodes.len() as u32;
        let inverted = thickness == 0.0;
        let chain = if self.packed_aux {
            chain_index
                | ((target_layer as u32) << AUX_PACKED_LAYER_SHIFT)
                | if inverted { AUX_PACKED_INVERTED } else { 0 }
        } else {
            chain_index
        };
        self.aux_nodes.push(AuxNode { chain, scratch: 0 });
        if !self.packed_aux {
            self.aux_layers
                .push(target_layer as u16 | if inverted { AUX_INVERTED } else { 0 });
        }
        self.next_direct.push(u32::MAX);
        self.previous_direct.push(u32::MAX);
        dummy
    }

    fn reserve_aux(&mut self, capacity: usize) {
        self.packed_aux =
            self.layers.len() <= 255 && self.chains.len() <= AUX_PACKED_CHAIN_MASK as usize;
        self.aux_nodes.reserve_exact(capacity);
        self.next_direct.reserve_exact(capacity);
        self.previous_direct.reserve_exact(capacity);
        if !self.packed_aux {
            self.aux_layers.reserve_exact(capacity);
        }
    }

    fn split_long_edges(&mut self) {
        for layer_index in 0..self.layers.len() - 1 {
            let nodes = self.layers[layer_index].clone();
            for node_index in nodes {
                let ports = self.ports_of(node_index as usize).to_vec();
                for port_index in ports {
                    let outgoing = self.outgoing(port_index).to_vec();
                    for edge_index in outgoing {
                        let target = self.edge(edge_index as usize).target;
                        let target_node = self.port_owner_of(target as usize);
                        let target_layer = self.node(target_node as usize).layer as usize;

                        if target_layer != layer_index && target_layer != layer_index + 1 {
                            self.split_edge(edge_index, layer_index + 1);
                        }
                    }
                }
            }
        }
    }

    fn split_edge(&mut self, edge_index: u32, target_layer: usize) {
        let thickness = self.edge(edge_index as usize).thickness;
        self.split_edge_with_thickness(edge_index, target_layer, thickness);
    }

    fn split_edge_with_thickness(&mut self, edge_index: u32, target_layer: usize, thickness: f64) {
        let old_target = self.edge(edge_index as usize).target;
        let (chain_index, previous, next) = if edge_index < self.edges.len() as u32 {
            (
                edge_index,
                u32::MAX,
                self.chains[edge_index as usize].first_dummy,
            )
        } else {
            let previous = edge_index - self.edges.len() as u32;
            (
                self.chain_of(previous as usize),
                previous,
                self.next_dummy(previous as usize),
            )
        };
        let dummy = self.push_aux_node(chain_index, target_layer, thickness);
        if thickness != 0.0 && self.chains[chain_index as usize].first_dummy == u32::MAX {
            self.chains[chain_index as usize].first_dummy = dummy;
        }
        if previous != u32::MAX {
            self.set_next(previous as usize, dummy);
        }
        self.set_previous(dummy as usize, previous);
        self.set_next(dummy as usize, next);
        if next != u32::MAX {
            self.set_previous(next as usize, dummy);
        }
        let node_index = self.nodes.len() as u32 + dummy;
        self.layers[target_layer].push(node_index);
        let input = (self.dummy_port_base as u32) + dummy * 2;
        let new_edge = self.edges.len() as u32 + dummy;
        let incoming_position = self
            .incoming(old_target)
            .iter()
            .position(|candidate| candidate == edge_index)
            .unwrap_or(0);
        self.set_edge_target(edge_index as usize, input);
        if old_target < self.ports.len() as u32 {
            self.replace_incoming(old_target, incoming_position, new_edge);
        }
    }

    fn assign_port_sides(&mut self) {
        for node_index in 0..self.nodes.len() {
            for port_offset in self.node_port_offsets[node_index] as usize
                ..self.node_port_offsets[node_index + 1] as usize
            {
                let port_index = self.node_port_ids[port_offset];
                let port = &mut self.ports[port_index as usize];
                port.side = if ((port.incoming_end - port.incoming_start) as isize
                    - (port.outgoing_end - port.outgoing_start) as isize)
                    < 0
                {
                    PortSide::East
                } else {
                    PortSide::West
                };
                if port.original != u32::MAX {
                    if let Some(original) = self.original_ports[port.original as usize].as_ref() {
                        original.lock().set_side(port.side);
                    }
                }
            }
            let original = self.node(node_index).original;
            if original != u32::MAX {
                if let Some(original) = self.original_nodes[original as usize].as_ref() {
                    original.lock().set_property(
                        LayeredOptions::PORT_CONSTRAINTS,
                        Some(PortConstraints::FixedSide),
                    );
                }
            }
        }
    }

    fn process_inverted_ports(&mut self) {
        for node_index in 0..self.nodes.len() {
            let layer = self.nodes[node_index].layer as usize;
            for port_index in self.ports_of(node_index).to_vec() {
                match self.port_side_of(port_index as usize) {
                    PortSide::East => {
                        for edge_index in self.incoming(port_index).to_vec() {
                            let source = self.edge(edge_index as usize).source;
                            if self.port_owner_of(source as usize) != node_index as u32 {
                                self.split_edge_with_thickness(edge_index, layer, 0.0);
                            }
                        }
                    }
                    PortSide::West => {
                        for edge_index in self.outgoing(port_index).to_vec() {
                            let target = self.edge(edge_index as usize).target;
                            if self.port_owner_of(target as usize) != node_index as u32 {
                                self.split_edge_with_thickness(edge_index, layer, 0.0);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn sort_ports(&mut self) {
        for node_index in 0..self.nodes.len() {
            let start = self.node_port_offsets[node_index] as usize;
            let end = self.node_port_offsets[node_index + 1] as usize;
            let all_ports = &self.ports;
            let ports = &mut self.node_port_ids[start..end];
            java_tim_sort(ports, |&first, &second| {
                let first_side = all_ports[first as usize].side;
                let second_side = all_ports[second as usize].side;
                first_side.cmp(&second_side) as i32
            });
            reverse_west_and_south(ports, all_ports);
        }
    }

    fn minimize_crossings(&mut self) {
        // Implemented below; kept separate from graph construction and placement.
        self.crossing_minimization();
    }

    fn place_nodes(&mut self, graph: &mut LGraph) {
        self.linear_segments_placement(graph);
        self.finish_geometry(graph);
    }

    fn synchronize_original_features(&mut self) {
        let old_offsets = std::mem::take(&mut self.node_port_offsets);
        let old_port_ids = std::mem::take(&mut self.node_port_ids);
        let mut port_map = FxHashMap::default();
        for (index, port) in self.ports.iter().enumerate() {
            if port.original != u32::MAX {
                let port_id = if index < self.dummy_port_base {
                    index as u32
                } else {
                    *self
                        .restored_port_slots
                        .iter()
                        .find(|(_, slot)| **slot == index as u32)
                        .map(|(id, _)| id)
                        .expect("restored port slot has no port id")
                };
                if let Some(original_port) = self.original_ports[port.original as usize].as_ref() {
                    port_map.insert(std::sync::Arc::as_ptr(original_port) as usize, port_id);
                }
            }
        }
        self.node_port_offsets.push(0);
        for node_index in 0..self.nodes.len() {
            let old_range = old_offsets[node_index] as usize..old_offsets[node_index + 1] as usize;
            let original_node = self.node(node_index).original;
            if original_node == u32::MAX {
                self.node_port_ids
                    .extend_from_slice(&old_port_ids[old_range]);
            } else {
                let Some(original) = self.original_nodes[original_node as usize].as_ref() else {
                    self.node_port_ids
                        .extend_from_slice(&old_port_ids[old_range]);
                    continue;
                };
                let (size, margin, original_ports) = {
                    let mut guard = original.lock();
                    (
                        *guard.shape().size_ref(),
                        guard.margin().clone(),
                        guard.ports().clone(),
                    )
                };
                self.nodes[node_index].size = size;
                self.nodes[node_index].margin = margin;
                for original_port in original_ports {
                    let key = std::sync::Arc::as_ptr(&original_port) as usize;
                    let port_index = if let Some(&index) = port_map.get(&key) {
                        index
                    } else {
                        let original_index = self.original_ports.len() as u32;
                        let index = self.port_count() as u32;
                        let storage_index = self.ports.len() as u32;
                        self.restored_port_slots.insert(index, storage_index);
                        self.original_ports.push(Some(original_port.clone()));
                        let (side, position) = {
                            let mut guard = original_port.lock();
                            (guard.side(), *guard.shape().position_ref())
                        };
                        self.ports.push(CompactPort {
                            original: original_index,
                            owner: node_index as u32,
                            side,
                            position,
                            anchor: *original_port.lock().anchor_ref(),
                            incoming_start: self.port_in_edges.len() as u32,
                            incoming_end: self.port_in_edges.len() as u32,
                            outgoing_start: self.port_out_edges.len() as u32,
                            outgoing_end: self.port_out_edges.len() as u32,
                        });
                        port_map.insert(key, index);
                        index
                    };
                    let (side, position) = {
                        let mut guard = original_port.lock();
                        (guard.side(), *guard.shape().position_ref())
                    };
                    let slot = self.original_port_slot(port_index).unwrap();
                    self.ports[slot].side = side;
                    self.ports[slot].position = position;
                    self.ports[slot].anchor = *original_port.lock().anchor_ref();
                    self.node_port_ids.push(port_index);
                }
            }
            self.node_port_offsets.push(self.node_port_ids.len() as u32);
        }
    }

    fn drop_non_self_originals_for_positions(&mut self, _graph: &mut LGraph, has_self_loops: bool) {
        if !DIRECT_POSITIONS.with(Cell::get) || has_self_loops {
            return;
        }
        for node in self.original_nodes.iter().flatten() {
            if !SelfLoopHolder::needs_self_loop_processing(node) {
                node.lock().ports_mut().clear();
            }
        }
        for index in 0..self.original_ports.len() {
            let owner = self.original_ports[index]
                .as_ref()
                .and_then(|port| port.lock().node());
            let keep = owner
                .as_ref()
                .is_some_and(SelfLoopHolder::needs_self_loop_processing);
            if !keep {
                self.original_ports[index] = None;
            }
        }
    }

    fn drop_original_ports_for_positions(&mut self, graph: &mut LGraph) {
        if !DIRECT_POSITIONS.with(Cell::get) {
            return;
        }
        for layer in graph.layers() {
            for node in layer.lock().nodes() {
                node.lock().ports_mut().clear();
            }
        }
        self.original_ports.fill(None);
    }

    fn clear_originals_for_positions(&mut self, graph: &mut LGraph) {
        if DIRECT_POSITIONS.with(Cell::get) {
            for layer in graph.layers() {
                for node in layer.lock().nodes() {
                    node.lock().ports_mut().clear();
                }
            }
            self.original_nodes.fill(None);
            self.original_ports.fill(None);
        }
    }

    fn transfer_order(&self, graph: &mut LGraph) {
        let mut node_order = vec![0i32; self.nodes.len()];
        for layer in &self.layers {
            for (position, &node) in layer.iter().enumerate() {
                if (node as usize) < self.nodes.len() {
                    node_order[node as usize] = position as i32;
                }
            }
        }
        for (node_index, node) in self.nodes.iter().enumerate() {
            if node.original == u32::MAX {
                continue;
            }
            let Some(original) = self.original_nodes[node.original as usize].as_ref() else {
                continue;
            };
            let mut original_guard = original.lock();
            original_guard.shape().graph_element().id = node_order[node_index];
            original_guard.ports_mut().clear();
            original_guard
                .ports_mut()
                .extend(self.ports_of(node_index).iter().filter_map(|port| {
                    let index = self.port(port as usize).original as usize;
                    self.original_ports[index].clone()
                }));
            original_guard.set_property(
                LayeredOptions::PORT_CONSTRAINTS,
                Some(PortConstraints::FixedOrder),
            );
        }
        for (layer_index, layer) in graph.layers().iter().enumerate() {
            let mut layer_guard = layer.lock();
            layer_guard.nodes_mut().clear();
            layer_guard
                .nodes_mut()
                .extend(self.layers[layer_index].iter().filter_map(|&node| {
                    let node = node as usize;
                    if node >= self.nodes.len() {
                        return None;
                    }
                    let index = self.nodes[node].original;
                    if index == u32::MAX {
                        None
                    } else {
                        self.original_nodes[index as usize].clone()
                    }
                }));
        }
    }

    fn transfer(&mut self, graph: &mut LGraph) {
        if DIRECT_POSITIONS.with(Cell::get) && self.position_indices.len() == self.nodes.len() {
            POSITIONS_COMPACT_COMPLETED.with(|completed| completed.set(true));
            for node in &self.nodes {
                if let Some(original) = self.original_nodes[node.original as usize].as_ref() {
                    *original.lock().shape().position() = node.position;
                }
            }
            PENDING_POSITIONS.with(|pending| {
                let mut pending = pending.borrow_mut();
                pending.extend(self.nodes.iter().zip(&self.position_indices).filter_map(
                    |(node, output_index)| {
                        if !pending_id_insert(*output_index) {
                            return None;
                        }
                        self.original_nodes[node.original as usize]
                            .as_ref()
                            .map(|original_node| (*output_index, original_node.clone()))
                    },
                ));
            });
            self.transfer_order(graph);
            return;
        }
        for (node_index, node) in self.nodes.iter().enumerate() {
            if node.original == u32::MAX {
                continue;
            }
            let original = self.original_nodes[node.original as usize]
                .as_ref()
                .expect("full JSON keeps original nodes");
            let mut original_guard = original.lock();
            *original_guard.shape().position() = node.position;
            for port_index in self.ports_of(node_index) {
                let port = self.port(port_index as usize);
                let original_port = self.original_ports[port.original as usize]
                    .as_ref()
                    .expect("full JSON keeps original ports");
                let mut port_guard = original_port.lock();
                *port_guard.shape().position() = port.position;
                port_guard.set_side(port.side);
            }
        }
        self.transfer_order(graph);
    }
}

fn reverse_west_and_south(ports: &mut [u32], all_ports: &[CompactPort]) {
    if ports.len() <= 1 {
        return;
    }
    let (south_low, south_high) = port_side_range(ports, all_ports, PortSide::South);
    reverse_port_range(ports, south_low, south_high);
    let (west_low, west_high) = port_side_range(ports, all_ports, PortSide::West);
    reverse_port_range(ports, west_low, west_high);
}

fn port_side_range(ports: &[u32], all_ports: &[CompactPort], side: PortSide) -> (usize, usize) {
    if ports.is_empty() {
        return (0, 0);
    }
    let mut current_side = all_ports[ports[0] as usize].side;
    let lower = side_ordinal(side);
    let upper = lower + 1;
    let mut low = 0;
    while low < ports.len() - 1 && side_ordinal(current_side) < lower {
        low += 1;
        current_side = all_ports[ports[low] as usize].side;
    }
    let mut high = low;
    while high < ports.len() - 1 && side_ordinal(current_side) < upper {
        high += 1;
        current_side = all_ports[ports[low] as usize].side;
    }
    (low, high)
}

fn reverse_port_range(ports: &mut [u32], low: usize, high: usize) {
    if high > low + 2 {
        ports[low..high].reverse();
    }
}

fn side_ordinal(side: PortSide) -> i32 {
    match side {
        PortSide::Undefined => 0,
        PortSide::North => 1,
        PortSide::East => 2,
        PortSide::South => 3,
        PortSide::West => 4,
    }
}

// These methods are split into a second impl block below to keep the graph
// representation independent from the algorithm implementations.
impl CompactGraph {
    fn crossing_minimization(&mut self) {
        crossing::minimize(self);
    }

    fn linear_segments_placement(&mut self, graph: &mut LGraph) {
        placement::linear_segments(self, graph);
    }

    fn finish_geometry(&mut self, graph: &mut LGraph) {
        placement::finish_geometry(self, graph);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_random_matches_shared_random_and_restores_state() {
        let shared = Random::new(123);
        let mut expected = Random::new(123);
        let mut actual = CompactRandom::new(shared.clone());
        for index in 0..100 {
            if index == 47 {
                actual.set_seed(456);
                expected.set_seed(456);
            }
            match index % 4 {
                0 => assert_eq!(
                    actual.next_float().to_bits(),
                    expected.next_float().to_bits()
                ),
                1 => assert_eq!(
                    actual.next_double().to_bits(),
                    expected.next_double().to_bits()
                ),
                2 => assert_eq!(actual.next_boolean(), expected.next_boolean()),
                _ => assert_eq!(actual.next_long(), expected.next_long()),
            }
        }
        actual.sync();
        assert_eq!(shared.try_local_state(), expected.try_local_state());
    }
}
