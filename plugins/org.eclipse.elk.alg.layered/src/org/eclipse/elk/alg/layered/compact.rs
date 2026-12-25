//! Compact implementation of the flat, geometry-only layered pipeline.
//!
//! Long-edge-heavy graphs can contain millions of dummy nodes. The generic
//! graph representation is intentionally flexible; this module keeps the same
//! algorithmic operations in integer-indexed arrays for the restricted feature
//! set used by direct-edge renderers.

use rustc_hash::FxHashMap;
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

use crate::org::eclipse::elk::alg::layered::graph::{
    LGraph, LMargin, LNodeRef, LPortRef, NodeType,
};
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

impl CompactNode {
    fn is_long_edge(&self) -> bool {
        self.node_type == NodeType::LongEdge
    }
}

#[derive(Clone)]
struct CompactPort {
    original: u32,
    owner: u32,
    side: PortSide,
    position: KVector,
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

struct CompactGraph {
    nodes: Vec<CompactNode>,
    ports: Vec<CompactPort>,
    original_nodes: Vec<LNodeRef>,
    original_ports: Vec<LPortRef>,
    edges: Vec<CompactEdge>,
    node_port_offsets: Vec<u32>,
    node_port_ids: Vec<u32>,
    port_in_edges: Vec<u32>,
    port_out_edges: Vec<u32>,
    layers: Vec<Vec<u32>>,
    random: Random,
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
    if trace {
        let auxiliary_nodes = compact
            .edges
            .iter()
            .map(|edge| {
                let source_layer = compact.nodes[compact.ports[edge.source as usize].owner as usize].layer;
                let target_layer = compact.nodes[compact.ports[edge.target as usize].owner as usize].layer;
                target_layer.saturating_sub(source_layer + 1) as u128
            })
            .sum::<u128>();
        eprintln!(
            "compact_initial nodes={} ports={} edges={} layers={} auxiliary_nodes={auxiliary_nodes}",
            compact.nodes.len(),
            compact.ports.len(),
            compact.edges.len(),
            compact.layers.len()
        );
    }
    if monitor.is_canceled() {
        monitor.done();
        return false;
    }
    compact.split_long_edges();
    if trace {
        eprintln!(
            "compact_build_ms: {} nodes={} ports={} edges={}",
            step.unwrap().elapsed().as_millis(),
            compact.nodes.len(),
            compact.ports.len(),
            compact.edges.len()
        );
    }
    if monitor.is_canceled() {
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
    if monitor.is_canceled() {
        monitor.done();
        return false;
    }
    step = trace.then(std::time::Instant::now);
    compact.minimize_crossings();
    if trace {
        eprintln!(
            "compact_crossing_ms: {}",
            step.unwrap().elapsed().as_millis()
        );
    }
    if monitor.is_canceled() {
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
    }
    step = trace.then(std::time::Instant::now);
    compact.place_nodes(graph);
    if trace {
        eprintln!(
            "compact_placement_ms: {}",
            step.unwrap().elapsed().as_millis()
        );
    }
    step = trace.then(std::time::Instant::now);
    compact.transfer(graph);
    if trace {
        eprintln!(
            "compact_transfer_ms: {}",
            step.unwrap().elapsed().as_millis()
        );
    }
    // Once placement starts, finish and transfer it even if cancellation was
    // requested; the caller observes cancellation before the next processor.
    monitor.done();
    true
}

impl CompactGraph {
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
        let port = &self.ports[port as usize];
        let start = port.incoming_start as usize;
        let end = port.incoming_end as usize;
        self.port_in_edges
            .copy_within(start + index + 1..end, start + index);
        self.port_in_edges[end - 1] = new_edge;
    }

    fn incoming(&self, port: u32) -> &[u32] {
        let port = &self.ports[port as usize];
        &self.port_in_edges[port.incoming_start as usize..port.incoming_end as usize]
    }

    fn outgoing(&self, port: u32) -> &[u32] {
        let port = &self.ports[port as usize];
        &self.port_out_edges[port.outgoing_start as usize..port.outgoing_end as usize]
    }

    fn ports_of(&self, node: usize) -> &[u32] {
        &self.node_port_ids
            [self.node_port_offsets[node] as usize..self.node_port_offsets[node + 1] as usize]
    }

    fn ports_of_mut(&mut self, node: usize) -> &mut [u32] {
        &mut self.node_port_ids
            [self.node_port_offsets[node] as usize..self.node_port_offsets[node + 1] as usize]
    }

    fn build(graph: &mut LGraph) -> Self {
        let mut compact = CompactGraph {
            nodes: Vec::new(),
            ports: Vec::new(),
            original_nodes: Vec::new(),
            original_ports: Vec::new(),
            edges: Vec::new(),
            node_port_offsets: vec![0],
            node_port_ids: Vec::new(),
            port_in_edges: Vec::new(),
            port_out_edges: Vec::new(),
            layers: Vec::new(),
            random: graph
                .get_property(InternalProperties::RANDOM)
                .unwrap_or_default(),
            thoroughness: graph
                .get_property(LayeredOptions::THOROUGHNESS)
                .unwrap_or(1),
        };
        let mut port_map = FxHashMap::default();
        let mut edge_map = FxHashMap::default();
        let layers = graph.layers().clone();
        for (layer_index, layer) in layers.iter().enumerate() {
            let nodes = layer.lock().nodes().clone();
            compact.layers.push(Vec::with_capacity(nodes.len()));
            for node in nodes {
                let node_index = compact.nodes.len() as u32;
                compact.layers[layer_index].push(node_index);
                let mut node_guard = node.lock();
                compact.original_nodes.push(node.clone());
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
                    compact.original_ports.push(port.clone());
                    compact.ports.push(CompactPort {
                        original: (compact.original_ports.len() - 1) as u32,
                        owner: node_index,
                        side: PortSide::Undefined,
                        position: *port_guard.shape().position_ref(),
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
        compact
    }

    fn split_long_edges(&mut self) {
        for layer_index in 0..self.layers.len() - 1 {
            let nodes = self.layers[layer_index].clone();
            for node_index in nodes {
                let ports = self.ports_of(node_index as usize).to_vec();
                for port_index in ports {
                    let outgoing = self.outgoing(port_index).to_vec();
                    for edge_index in outgoing {
                        let target = self.edges[edge_index as usize].target;
                        let target_node = self.ports[target as usize].owner;
                        let target_layer = self.nodes[target_node as usize].layer as usize;
                        if target_layer != layer_index && target_layer != layer_index + 1 {
                            self.split_edge(edge_index, layer_index + 1);
                        }
                    }
                }
            }
        }
    }

    fn split_edge(&mut self, edge_index: u32, target_layer: usize) {
        let thickness = self.edges[edge_index as usize].thickness;
        self.split_edge_with_thickness(edge_index, target_layer, thickness);
    }

    fn split_edge_with_thickness(&mut self, edge_index: u32, target_layer: usize, thickness: f64) {
        let old_target = self.edges[edge_index as usize].target;
        let node_index = self.nodes.len() as u32;
        self.nodes.push(CompactNode {
            original: u32::MAX,
            node_type: NodeType::LongEdge,
            layer: target_layer as u32,
            size: KVector::with_values(0.0, thickness),
            position: KVector::new(),
            alignment: Alignment::Automatic,
            margin: LMargin::new(),
        });
        self.layers[target_layer].push(node_index);
        let input = self.new_port(node_index, PortSide::West, thickness);
        let output = self.new_port(node_index, PortSide::East, thickness);
        self.node_port_ids.extend([input, output]);
        self.node_port_offsets.push(self.node_port_ids.len() as u32);

        let incoming_position = self
            .incoming(old_target)
            .iter()
            .position(|&candidate| candidate == edge_index)
            .unwrap_or(0);
        let new_edge = self.edges.len() as u32;
        self.edges[edge_index as usize].target = input;
        self.push_incoming(input, edge_index);

        let (source, priority) = {
            let edge = self.edges[edge_index as usize];
            (output, edge.priority)
        };
        self.edges.push(CompactEdge {
            source,
            target: old_target,
            priority,
            thickness,
        });
        self.push_outgoing(output, new_edge);
        self.replace_incoming(old_target, incoming_position, new_edge);
    }

    fn new_port(&mut self, owner: u32, side: PortSide, thickness: f64) -> u32 {
        let index = self.ports.len() as u32;
        self.ports.push(CompactPort {
            original: u32::MAX,
            owner,
            side,
            position: KVector::with_values(0.0, (thickness / 2.0).floor()),
            incoming_start: self.port_in_edges.len() as u32,
            incoming_end: self.port_in_edges.len() as u32,
            outgoing_start: self.port_out_edges.len() as u32,
            outgoing_end: self.port_out_edges.len() as u32,
        });
        index
    }

    fn assign_port_sides(&mut self) {
        for node_index in 0..self.nodes.len() {
            if self.nodes[node_index].is_long_edge() {
                continue;
            }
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
                    self.original_ports[port.original as usize]
                        .lock()
                        .set_side(port.side);
                }
            }
            let original = self.nodes[node_index].original;
            if original != u32::MAX {
                self.original_nodes[original as usize].lock().set_property(
                    LayeredOptions::PORT_CONSTRAINTS,
                    Some(PortConstraints::FixedSide),
                );
            }
        }
    }

    fn process_inverted_ports(&mut self) {
        for node_index in 0..self.nodes.len() {
            if self.nodes[node_index].is_long_edge() {
                continue;
            }
            let layer = self.nodes[node_index].layer as usize;
            for port_index in self.ports_of(node_index).to_vec() {
                match self.ports[port_index as usize].side {
                    PortSide::East => {
                        for edge_index in self.incoming(port_index).to_vec() {
                            let source = self.edges[edge_index as usize].source;
                            if self.ports[source as usize].owner != node_index as u32 {
                                self.split_edge_with_thickness(edge_index, layer, 0.0);
                            }
                        }
                    }
                    PortSide::West => {
                        for edge_index in self.outgoing(port_index).to_vec() {
                            let target = self.edges[edge_index as usize].target;
                            if self.ports[target as usize].owner != node_index as u32 {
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
            if !self.nodes[node_index].is_long_edge() {
                reverse_west_and_south(ports, all_ports);
            }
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
                port_map.insert(
                    std::sync::Arc::as_ptr(&self.original_ports[port.original as usize]) as usize,
                    index as u32,
                );
            }
        }
        self.node_port_offsets.push(0);
        for node_index in 0..self.nodes.len() {
            let old_range = old_offsets[node_index] as usize..old_offsets[node_index + 1] as usize;
            let original_node = self.nodes[node_index].original;
            if original_node == u32::MAX {
                self.node_port_ids
                    .extend_from_slice(&old_port_ids[old_range]);
            } else {
                let original = &self.original_nodes[original_node as usize];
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
                        let index = self.ports.len() as u32;
                        self.original_ports.push(original_port.clone());
                        let (side, position) = {
                            let mut guard = original_port.lock();
                            (guard.side(), *guard.shape().position_ref())
                        };
                        self.ports.push(CompactPort {
                            original: original_index,
                            owner: node_index as u32,
                            side,
                            position,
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
                    self.ports[port_index as usize].side = side;
                    self.ports[port_index as usize].position = position;
                    self.node_port_ids.push(port_index);
                }
            }
            self.node_port_offsets.push(self.node_port_ids.len() as u32);
        }
    }

    fn transfer_order(&self, graph: &mut LGraph) {
        for (node_index, node) in self.nodes.iter().enumerate() {
            if node.original == u32::MAX {
                continue;
            }
            let original = &self.original_nodes[node.original as usize];
            let mut original_guard = original.lock();
            original_guard.shape().graph_element().id = self.layers[node.layer as usize]
                .iter()
                .position(|&candidate| candidate == node_index as u32)
                .unwrap_or(0) as i32;
            original_guard.ports_mut().clear();
            original_guard
                .ports_mut()
                .extend(self.ports_of(node_index).iter().map(|&port| {
                    let index = self.ports[port as usize].original as usize;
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
                    let index = self.nodes[node as usize].original;
                    (index != u32::MAX).then(|| self.original_nodes[index as usize].clone())
                }));
        }
    }

    fn transfer(&mut self, graph: &mut LGraph) {
        for (node_index, node) in self.nodes.iter().enumerate() {
            if node.original == u32::MAX {
                continue;
            }
            let original = &self.original_nodes[node.original as usize];
            let mut original_guard = original.lock();
            *original_guard.shape().position() = node.position;
            for &port_index in self.ports_of(node_index) {
                let port = &self.ports[port_index as usize];
                let original_port = &self.original_ports[port.original as usize];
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
