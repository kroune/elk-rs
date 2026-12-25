use std::collections::VecDeque;

use rustc_hash::FxHashMap;
use std::sync::{Arc, LazyLock};

use crate::org::eclipse::elk::alg::layered::graph::{
    LGraph, LNodeRef, LPortRef, LayerRef, NodeType,
};
use crate::org::eclipse::elk::alg::layered::intermediate::IntermediateProcessorStrategy;
use crate::org::eclipse::elk::alg::layered::options::{
    GraphProperties, InternalProperties, LayeredOptions, Spacings,
};
use crate::org::eclipse::elk::alg::layered::LayeredPhases;
use org_eclipse_elk_core::org::eclipse::elk::core::alg::i_layout_phase::ILayoutPhase;
use org_eclipse_elk_core::org::eclipse::elk::core::alg::layout_processor_configuration::LayoutProcessorConfiguration;
use org_eclipse_elk_core::org::eclipse::elk::core::util::IElkProgressMonitor;

static HIERARCHY_PROCESSING_ADDITIONS: LazyLock<
    LayoutProcessorConfiguration<LayeredPhases, LGraph>,
> = LazyLock::new(|| {
    let mut config = LayoutProcessorConfiguration::create();
    config.add_before(
        LayeredPhases::P5EdgeRouting,
        Arc::new(IntermediateProcessorStrategy::HierarchicalPortPositionProcessor),
    );
    config
});

#[derive(Clone)]
struct LinearSegment {
    nodes: Vec<LNodeRef>,
    id: usize,
    index_in_last_layer: isize,
    last_layer: isize,
    deflection: f64,
    weight: i32,
    node_type: NodeType,
}

impl LinearSegment {
    fn new(id: usize) -> Self {
        LinearSegment {
            nodes: Vec::new(),
            id,
            index_in_last_layer: -1,
            last_layer: -1,
            deflection: 0.0,
            weight: 0,
            node_type: NodeType::Normal,
        }
    }

    fn split(&mut self, node: &LNodeRef, new_id: usize) -> LinearSegment {
        let node_index = self
            .nodes
            .iter()
            .position(|candidate| Arc::ptr_eq(candidate, node))
            .unwrap_or(0);
        let new_nodes = self.nodes.split_off(node_index);
        for moved in &new_nodes {
            set_node_id(moved, new_id as i32);
        }
        let mut new_segment = LinearSegment::new(new_id);
        new_segment.nodes = new_nodes;
        new_segment.node_type = self.node_type;
        new_segment
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    ForwPendulum,
    BackwPendulum,
    Rubber,
}

#[derive(Debug)]
struct DeflectionEdge {
    other_node: u32,
    priority: i32,
    outgoing: bool,
    own_port_y: f64,
    own_anchor_y: f64,
    other_port_y: f64,
    other_anchor_y: f64,
}

/// Static P4 topology and a mirror of node Y coordinates. Nodes belonging to
/// segments come first, in segment order, so per-node and per-segment CSR ranges
/// need no additional indirection in the balancing loop.
struct RegionNeighbor {
    node1: u32,
    node2: u32,
    segment1: u32,
    segment2: u32,
    spacing: f64,
}

struct DeflectionTopology {
    node_indices: FxHashMap<usize, u32>,
    node_segment: Vec<u32>,
    input_priorities: Vec<i32>,
    output_priorities: Vec<i32>,
    node_y: Vec<f64>,
    node_size_y: Vec<f64>,
    node_margin_top: Vec<f64>,
    node_margin_bottom: Vec<f64>,
    segment_node_offsets: Vec<u32>,
    edge_offsets: Vec<u32>,
    edges: Vec<DeflectionEdge>,
    region_neighbors: Vec<RegionNeighbor>,
    region_layer_offsets: Vec<u32>,
}

impl DeflectionTopology {
    fn new(segments: &[LinearSegment], layers: &[Vec<LNodeRef>], spacings: &Spacings) -> Self {
        let node_count = segments.iter().map(|segment| segment.nodes.len()).sum();
        let mut topology = Self {
            node_indices: FxHashMap::with_capacity_and_hasher(node_count, Default::default()),
            node_segment: Vec::with_capacity(node_count),
            input_priorities: Vec::with_capacity(node_count),
            output_priorities: Vec::with_capacity(node_count),
            node_y: Vec::with_capacity(node_count),
            node_size_y: Vec::with_capacity(node_count),
            node_margin_top: Vec::with_capacity(node_count),
            node_margin_bottom: Vec::with_capacity(node_count),
            segment_node_offsets: Vec::with_capacity(segments.len() + 1),
            edge_offsets: Vec::with_capacity(node_count + 1),
            edges: Vec::new(),
            region_neighbors: Vec::new(),
            region_layer_offsets: Vec::with_capacity(layers.len() + 1),
        };
        for (segment_index, segment) in segments.iter().enumerate() {
            topology
                .segment_node_offsets
                .push(topology.node_y.len() as u32);
            for node in &segment.nodes {
                topology.intern_node(node, segment_index as u32);
            }
        }
        topology
            .segment_node_offsets
            .push(topology.node_y.len() as u32);
        // Hierarchical processors can leave an endpoint outside the segment list.
        // Such endpoints are read-only neighbors, not nodes balanced by this phase.
        for layer in layers {
            for node in layer {
                topology.intern_layer_node(node);
            }
        }

        for (segment_index, segment) in segments.iter().enumerate() {
            for node in &segment.nodes {
                topology.edge_offsets.push(topology.edges.len() as u32);
                let ports = node.lock().ports().clone();
                for port in ports {
                    let (own_port_y, own_anchor_y) = port_y_parts(&port);
                    let outgoing_edges = port.lock().outgoing_edges().clone();
                    for edge in outgoing_edges {
                        topology.push_edge(
                            &edge,
                            segment_index as u32,
                            own_port_y,
                            own_anchor_y,
                            true,
                        );
                    }
                    let incoming_edges = port.lock().incoming_edges().clone();
                    for edge in incoming_edges {
                        topology.push_edge(
                            &edge,
                            segment_index as u32,
                            own_port_y,
                            own_anchor_y,
                            false,
                        );
                    }
                }
            }
        }
        topology.edge_offsets.push(topology.edges.len() as u32);
        for layer in layers {
            topology
                .region_layer_offsets
                .push(topology.region_neighbors.len() as u32);
            for pair in layer.windows(2) {
                let node1 = topology.intern_layer_node(&pair[0]);
                let node2 = topology.intern_layer_node(&pair[1]);
                let segment1 = topology.node_segment[node1 as usize];
                let segment2 = topology.node_segment[node2 as usize];
                if segment1 == segment2 {
                    continue;
                }
                topology.region_neighbors.push(RegionNeighbor {
                    node1,
                    node2,
                    segment1,
                    segment2,
                    spacing: spacings.get_vertical_spacing(&pair[0], &pair[1]),
                });
            }
        }
        topology
            .region_layer_offsets
            .push(topology.region_neighbors.len() as u32);
        topology
    }

    fn intern_layer_node(&mut self, node: &LNodeRef) -> u32 {
        let ptr = Arc::as_ptr(node) as usize;
        if let Some(&index) = self.node_indices.get(&ptr) {
            return index;
        }
        self.intern_node(node, node_id(node).max(0) as u32)
    }

    fn intern_node(&mut self, node: &LNodeRef, segment: u32) -> u32 {
        let ptr = Arc::as_ptr(node) as usize;
        if let Some(&index) = self.node_indices.get(&ptr) {
            return index;
        }
        let index = self.node_y.len() as u32;
        let (input, output, y, size_y, margin_top, margin_bottom) = {
            let mut guard = node.lock();
            (
                guard.linear_segment_priorities().0,
                guard.linear_segment_priorities().1,
                guard.shape().position_ref().y,
                guard.shape().size_ref().y,
                guard.margin().top,
                guard.margin().bottom,
            )
        };
        self.node_indices.insert(ptr, index);
        self.node_segment.push(segment);
        self.input_priorities.push(input);
        self.output_priorities.push(output);
        self.node_y.push(y);
        self.node_size_y.push(size_y);
        self.node_margin_top.push(margin_top);
        self.node_margin_bottom.push(margin_bottom);
        index
    }

    fn push_edge(
        &mut self,
        edge: &crate::org::eclipse::elk::alg::layered::graph::LEdgeRef,
        segment: u32,
        own_port_y: f64,
        own_anchor_y: f64,
        outgoing: bool,
    ) {
        let other_port = if outgoing {
            edge.lock().target()
        } else {
            edge.lock().source()
        };
        let Some(other_port) = other_port else {
            return;
        };
        let other_node = other_port.lock().node();
        let Some(other_node) = other_node else {
            return;
        };
        let other_index = self.intern_layer_node(&other_node);
        if self.node_segment[other_index as usize] == segment {
            return;
        }
        let (other_port_y, other_anchor_y) = port_y_parts(&other_port);
        let priority = edge
            .lock()
            .get_property(LayeredOptions::PRIORITY_STRAIGHTNESS)
            .unwrap_or(0);
        self.edges.push(DeflectionEdge {
            other_node: other_index,
            priority,
            outgoing,
            own_port_y,
            own_anchor_y,
            other_port_y,
            other_anchor_y,
        });
    }
}

fn port_y_parts(port: &LPortRef) -> (f64, f64) {
    let mut guard = port.lock();
    (guard.shape().position_ref().y, guard.anchor_ref().y)
}

pub struct LinearSegmentsNodePlacer {
    linear_segments: Vec<LinearSegment>,
    spacings: Option<Spacings>,
}

impl LinearSegmentsNodePlacer {
    pub fn new() -> Self {
        LinearSegmentsNodePlacer {
            linear_segments: Vec::new(),
            spacings: None,
        }
    }

    fn sort_linear_segments(&mut self, graph: &mut LGraph, monitor: &mut dyn IElkProgressMonitor) {
        let layers = graph.layers().clone();

        // initialize node ids and priorities
        for layer_ref in layers.iter() {
            let nodes = layer_ref.lock().nodes().clone();
            for node in nodes {
                set_node_id(&node, -1);
                let mut inprio = i32::MIN;
                let mut outprio = i32::MIN;
                let ports = node.lock().ports().clone();
                for port in ports {
                    let incoming = port.lock().incoming_edges().clone();
                    for edge in incoming {
                        let prio = {
                            let edge_guard = edge.lock();
                            edge_guard
                                .get_property(LayeredOptions::PRIORITY_STRAIGHTNESS)
                                .unwrap_or(0)
                        };
                        inprio = inprio.max(prio);
                    }
                    let outgoing = port.lock().outgoing_edges().clone();
                    for edge in outgoing {
                        let prio = {
                            let edge_guard = edge.lock();
                            edge_guard
                                .get_property(LayeredOptions::PRIORITY_STRAIGHTNESS)
                                .unwrap_or(0)
                        };
                        outprio = outprio.max(prio);
                    }
                }
                {
                    let mut node_guard = node.lock();
                    node_guard.set_linear_segment_priorities(inprio, outprio);
                }
            }
        }

        let mut segment_list: Vec<LinearSegment> = Vec::new();
        let mut next_id: usize = 0;
        for layer_ref in layers.iter() {
            let nodes = layer_ref.lock().nodes().clone();
            for node in nodes {
                if node_id(&node) < 0 {
                    let mut segment = LinearSegment::new(next_id);
                    next_id += 1;
                    Self::fill_segment(&node, &mut segment);
                    segment_list.push(segment);
                }
            }
        }

        let mut outgoing_list: Vec<Vec<usize>> = vec![Vec::new(); segment_list.len()];
        let mut incoming_count: Vec<i32> = vec![0; segment_list.len()];
        self.create_dependency_graph_edges(
            monitor,
            graph,
            &mut segment_list,
            &mut outgoing_list,
            &mut incoming_count,
        );

        let mut no_incoming: VecDeque<usize> = VecDeque::new();
        for (idx, count) in incoming_count.iter().enumerate() {
            if *count == 0 {
                no_incoming.push_back(idx);
            }
        }

        let mut new_ranks = vec![0usize; segment_list.len()];
        let mut next_rank = 0usize;
        while let Some(seg_index) = no_incoming.pop_front() {
            let seg_id = segment_list[seg_index].id;
            new_ranks[seg_id] = next_rank;
            next_rank += 1;

            let mut targets = Vec::new();
            std::mem::swap(&mut targets, &mut outgoing_list[seg_id]);
            for target in targets {
                if incoming_count[target] > 0 {
                    incoming_count[target] -= 1;
                    if incoming_count[target] == 0 {
                        no_incoming.push_back(target);
                    }
                }
            }
        }

        let mut linear_segments = vec![LinearSegment::new(0); segment_list.len()];
        for segment in segment_list.into_iter() {
            let rank = new_ranks[segment.id];
            let mut moved = segment.clone();
            moved.id = rank;
            for node in moved.nodes.iter() {
                set_node_id(node, rank as i32);
            }
            linear_segments[rank] = moved;
        }
        self.linear_segments = linear_segments;
    }

    fn create_dependency_graph_edges(
        &mut self,
        monitor: &mut dyn IElkProgressMonitor,
        graph: &mut LGraph,
        segment_list: &mut Vec<LinearSegment>,
        outgoing_list: &mut Vec<Vec<usize>>,
        incoming_count: &mut Vec<i32>,
    ) {
        let layers = graph.layers().clone();
        let mut next_id = segment_list.len();
        let mut layer_index = 0usize;

        for layer_ref in layers {
            let nodes = layer_ref.lock().nodes().clone();
            if nodes.is_empty() {
                continue;
            }

            // A split is needed when a later node occupied an earlier position in the
            // same previous layer. Compute that existence test for the whole layer in
            // one reverse pass instead of rescanning its suffix for every node.
            let mut split_at = vec![false; nodes.len()];
            let mut min_previous_indices = vec![isize::MAX; layer_index + 1];
            for index in (0..nodes.len()).rev() {
                let segment_id = node_id(&nodes[index]).max(0) as usize;
                let segment = &segment_list[segment_id];
                if segment.last_layer >= 0 && segment.index_in_last_layer >= 0 {
                    let last_layer = segment.last_layer as usize;
                    split_at[index] =
                        min_previous_indices[last_layer] < segment.index_in_last_layer;
                    min_previous_indices[last_layer] =
                        min_previous_indices[last_layer].min(segment.index_in_last_layer);
                }
            }

            let mut index_in_layer = 0usize;
            let mut previous_node: Option<LNodeRef> = None;

            let mut node_iter = nodes.iter();
            let mut current_node = node_iter.next().cloned();

            while let Some(node) = current_node {
                let current_segment_id = node_id(&node).max(0) as usize;

                let mut current_segment_id = current_segment_id;
                if split_at[index_in_layer] {
                    if let Some(prev_node) = previous_node.as_ref() {
                        let prev_id = node_id(prev_node).max(0) as usize;
                        incoming_count[current_segment_id] -= 1;
                        // Java `List.remove(Object)`: only the first of the dependencies on
                        // the current segment. Two segments that are next to each other in
                        // several layers have one dependency for each of those layers.
                        if let Some(position) = outgoing_list[prev_id]
                            .iter()
                            .position(|id| *id == current_segment_id)
                        {
                            outgoing_list[prev_id].remove(position);
                        }
                    }

                    let new_segment = {
                        let segment = &mut segment_list[current_segment_id];
                        segment.split(&node, next_id)
                    };
                    segment_list.push(new_segment);
                    outgoing_list.push(Vec::new());
                    incoming_count.push(if previous_node.is_some() { 1 } else { 0 });
                    if let Some(prev_node) = previous_node.as_ref() {
                        let prev_id = node_id(prev_node).max(0) as usize;
                        outgoing_list[prev_id].push(next_id);
                    }
                    current_segment_id = next_id;
                    next_id += 1;
                }

                if let Some(next_node) = node_iter.next().cloned() {
                    let next_segment_id = node_id(&next_node).max(0) as usize;
                    outgoing_list[current_segment_id].push(next_segment_id);
                    incoming_count[next_segment_id] += 1;
                    current_node = Some(next_node);
                } else {
                    current_node = None;
                }

                {
                    let segment = &mut segment_list[current_segment_id];
                    segment.last_layer = layer_index as isize;
                    segment.index_in_last_layer = index_in_layer as isize;
                }

                previous_node = Some(node);
                index_in_layer += 1;
            }

            layer_index += 1;
        }

        let _ = monitor;
    }

    fn fill_segment(root: &LNodeRef, segment: &mut LinearSegment) -> bool {
        // Use an explicit stack: long dummy chains overflow the fixed WASM call stack.
        let mut pending = vec![root.clone()];
        'node_walk: while let Some(node) = pending.pop() {
            if node_id(&node) >= 0 {
                continue;
            }

            set_node_id(&node, segment.id as i32);
            segment.nodes.push(node.clone());

            let node_type = node.lock().node_type();
            segment.node_type = node_type;

            if matches!(node_type, NodeType::LongEdge | NodeType::NorthSouthPort) {
                let ports = node.lock().ports().clone();
                for source_port in ports {
                    let successors = source_port.lock().successor_ports();
                    for target_port in successors {
                        let target_node = target_port.lock().node();
                        let Some(target_node) = target_node else {
                            continue;
                        };
                        let target_type = target_node.lock().node_type();
                        if !same_layer(&node, &target_node)
                            && matches!(target_type, NodeType::LongEdge | NodeType::NorthSouthPort)
                            && node_id(&target_node) < 0
                        {
                            // The recursive walk returns immediately after its first successful
                            // successor, so successors already queued here must not be visited.
                            pending.clear();
                            pending.push(target_node);
                            continue 'node_walk;
                        }
                    }
                }
            }
        }

        true
    }

    fn create_unbalanced_placement(&mut self, graph: &mut LGraph) {
        let spacings = self
            .spacings
            .as_ref()
            .expect("spacings required for unbalanced placement");
        let layers = graph.layers().clone();
        let layer_count = layers.len();
        let layer_positions = LayerPositions::new(&layers);
        let mut node_count = vec![0usize; layer_count];
        let mut recent_node: Vec<Option<LNodeRef>> = vec![None; layer_count];

        for segment in &self.linear_segments {
            let mut uppermost_place: f64 = 0.0;
            for node in &segment.nodes {
                let layer_idx = layer_positions.index_of(node);
                if layer_idx >= layer_count {
                    continue;
                }
                node_count[layer_idx] = node_count[layer_idx].saturating_add(1);
                let spacing = match recent_node[layer_idx].as_ref() {
                    Some(prev) => spacings.get_vertical_spacing(prev, node),
                    None => graph
                        .get_property(LayeredOptions::SPACING_EDGE_EDGE)
                        .unwrap_or(0.0),
                };
                let layer_size = {
                    let layer_guard = layers[layer_idx].lock();
                    layer_guard.size_ref().y
                };
                uppermost_place = uppermost_place.max(layer_size + spacing);
            }

            for node in &segment.nodes {
                let layer_idx = layer_positions.index_of(node);
                let margin_top = node_margin_top_a(node);
                let margin_bottom = node_margin_bottom_a(node);
                let size_y = node_size_y_a(node);
                {
                    let mut node_guard = node.lock();
                    node_guard.shape().position().y = uppermost_place + margin_top;
                }
                if let Some(layer_ref) = layers.get(layer_idx) {
                    let mut layer_guard = layer_ref.lock();
                    layer_guard.size().y = uppermost_place + margin_top + size_y + margin_bottom;
                }
                if layer_idx < recent_node.len() {
                    recent_node[layer_idx] = Some(node.clone());
                }
            }
        }
    }

    fn balance_placement(&mut self, graph: &mut LGraph) {
        let spacings = self
            .spacings
            .as_ref()
            .expect("spacings required for balancing")
            .clone();
        let deflection_dampening = graph
            .get_property(LayeredOptions::NODE_PLACEMENT_LINEAR_SEGMENTS_DEFLECTION_DAMPENING)
            .unwrap_or(0.0);
        let thoroughness = graph
            .get_property(LayeredOptions::THOROUGHNESS)
            .unwrap_or(1);
        let node_spacing = graph
            .get_property(LayeredOptions::SPACING_NODE_NODE)
            .unwrap_or(0.0);
        // Balancing changes coordinates and region links, never node order.
        // Reuse borrowed layer snapshots across all merge passes.
        let layer_nodes: Vec<Vec<LNodeRef>> = graph
            .layers()
            .iter()
            .map(|layer| layer.lock().nodes().clone())
            .collect();

        let topology_started =
            org_eclipse_elk_core::org::eclipse::elk::core::util::elk_trace::ElkTrace::global()
                .phase_timing
                .then(std::time::Instant::now);
        let mut topology = DeflectionTopology::new(&self.linear_segments, &layer_nodes, &spacings);
        topology.node_indices.clear();
        topology.node_indices.shrink_to_fit();
        topology.node_segment.clear();
        topology.node_segment.shrink_to_fit();
        if org_eclipse_elk_core::org::eclipse::elk::core::util::elk_trace::ElkTrace::global()
            .phase_timing
        {
            eprintln!(
                "linear_segments_topology_ms: {} nodes={} segments={} edges={} neighbors={}",
                topology_started.unwrap().elapsed().as_millis(),
                topology.node_y.len(),
                self.linear_segments.len(),
                topology.edges.len(),
                topology.region_neighbors.len()
            );
        }

        let mut pendulum_iters = 4;
        let mut final_iters = 3;
        let threshold = 20.0 / thoroughness as f64;
        let mut ready = false;
        let mut mode = Mode::ForwPendulum;
        let mut iterations = 0usize;
        // Java: `double lastTotalDeflection = Integer.MAX_VALUE`.
        let mut last_total_deflection = f64::from(i32::MAX);

        loop {
            iterations += 1;
            let incoming = mode != Mode::BackwPendulum;
            let outgoing = mode != Mode::ForwPendulum;
            let mut total_deflection = 0.0;
            let mut parents: Vec<u32> = (0..self.linear_segments.len() as u32).collect();
            let mut region_sizes = vec![1u32; self.linear_segments.len()];
            for index in 0..self.linear_segments.len() {
                let (deflection, weight) = self.compute_deflection(
                    &topology,
                    index,
                    incoming,
                    outgoing,
                    deflection_dampening,
                );
                self.linear_segments[index].deflection = deflection;
                self.linear_segments[index].weight = weight;
                total_deflection += deflection.abs();
            }

            while self.merge_regions(&topology, node_spacing, &mut parents, &mut region_sizes) {}

            let mut flat_node = 0usize;
            for index in 0..self.linear_segments.len() {
                let region_idx = region_index(&mut parents, index);
                let deflection = self.linear_segments[region_idx].deflection;
                for node in self.linear_segments[index].nodes.iter() {
                    if deflection != 0.0 {
                        let new_y = {
                            let mut node_guard = node.lock();
                            node_guard.shape().position().y += deflection;
                            node_guard.shape().position_ref().y
                        };
                        topology.node_y[flat_node] = new_y;
                    }
                    flat_node += 1;
                }
            }

            match mode {
                Mode::ForwPendulum | Mode::BackwPendulum => {
                    pendulum_iters -= 1;
                    if pendulum_iters <= 0
                        && (total_deflection < last_total_deflection
                            || -pendulum_iters > thoroughness)
                    {
                        mode = Mode::Rubber;
                        last_total_deflection = f64::from(i32::MAX);
                    } else if mode == Mode::ForwPendulum {
                        mode = Mode::BackwPendulum;
                        last_total_deflection = total_deflection;
                    } else {
                        mode = Mode::ForwPendulum;
                        last_total_deflection = total_deflection;
                    }
                }
                Mode::Rubber => {
                    ready = total_deflection >= last_total_deflection
                        || last_total_deflection - total_deflection < threshold;
                    last_total_deflection = total_deflection;
                    if ready {
                        final_iters -= 1;
                    }
                }
            }

            if ready && final_iters <= 0 {
                break;
            }
        }
        if org_eclipse_elk_core::org::eclipse::elk::core::util::elk_trace::ElkTrace::global()
            .phase_timing
        {
            eprintln!("linear_segments_balance_iterations: {iterations}");
        }
    }

    fn compute_deflection(
        &self,
        topology: &DeflectionTopology,
        segment_index: usize,
        incoming: bool,
        outgoing: bool,
        deflection_dampening: f64,
    ) -> (f64, i32) {
        let mut segment_deflection = 0.0;
        let mut node_weight_sum = 0;
        let node_start = topology.segment_node_offsets[segment_index] as usize;
        let node_end = topology.segment_node_offsets[segment_index + 1] as usize;
        for node_index in node_start..node_end {
            let input_prio = if incoming {
                topology.input_priorities[node_index]
            } else {
                i32::MIN
            };
            let output_prio = if outgoing {
                topology.output_priorities[node_index]
            } else {
                i32::MIN
            };
            let min_prio = input_prio.max(output_prio);
            let own_y = topology.node_y[node_index];
            let mut node_deflection = 0.0;
            let mut edge_weight_sum = 0;
            for edge_index in topology.edge_offsets[node_index] as usize
                ..topology.edge_offsets[node_index + 1] as usize
            {
                let edge = &topology.edges[edge_index];
                if (edge.outgoing && !outgoing) || (!edge.outgoing && !incoming) {
                    continue;
                }
                let other_index = edge.other_node as usize;
                let other_prio = topology.input_priorities[other_index]
                    .max(topology.output_priorities[other_index]);
                if edge.priority >= min_prio && edge.priority >= other_prio {
                    let other_pos =
                        (topology.node_y[other_index] + edge.other_port_y) + edge.other_anchor_y;
                    let port_pos = (own_y + edge.own_port_y) + edge.own_anchor_y;
                    node_deflection += other_pos - port_pos;
                    edge_weight_sum += 1;
                }
            }
            if edge_weight_sum > 0 {
                segment_deflection += node_deflection / edge_weight_sum as f64;
                node_weight_sum += 1;
            }
        }
        if node_weight_sum > 0 {
            (
                deflection_dampening * segment_deflection / node_weight_sum as f64,
                node_weight_sum,
            )
        } else {
            (0.0, 0)
        }
    }

    #[cfg(test)]
    #[allow(dead_code, clippy::needless_borrow)]
    fn compute_deflection_reference(
        &self,
        segment_index: usize,
        incoming: bool,
        outgoing: bool,
        deflection_dampening: f64,
    ) -> (f64, i32) {
        let mut segment_deflection = 0.0;
        let mut node_weight_sum = 0;
        let segment = &self.linear_segments[segment_index];

        for node in &segment.nodes {
            let mut node_deflection = 0.0;
            let mut edge_weight_sum = 0;
            let (input_prio, output_prio) = {
                let guard = node.lock();
                let input_prio = if incoming {
                    guard.linear_segment_priorities().0
                } else {
                    i32::MIN
                };
                let output_prio = if outgoing {
                    guard.linear_segment_priorities().1
                } else {
                    i32::MIN
                };
                (input_prio, output_prio)
            };
            let min_prio = input_prio.max(output_prio);

            let ports = node.lock().ports().clone();
            for port in ports {
                let port_pos = port_position_y_a(node, &port);
                if outgoing {
                    let outgoing_edges = port.lock().outgoing_edges().clone();
                    for edge in outgoing_edges {
                        let other_port = edge.lock().target();
                        let Some(other_port) = other_port else {
                            continue;
                        };
                        let other_node = other_port.lock().node();
                        let Some(other_node) = other_node else {
                            continue;
                        };
                        let other_segment = node_id(&other_node).max(0) as usize;
                        if other_segment != segment_index {
                            let other_prio = {
                                let node_guard = other_node.lock();
                                let (input, output) = node_guard.linear_segment_priorities();
                                input.max(output)
                            };
                            let prio = {
                                let edge_guard = edge.lock();
                                edge_guard
                                    .get_property(LayeredOptions::PRIORITY_STRAIGHTNESS)
                                    .unwrap_or(0)
                            };
                            if prio >= min_prio && prio >= other_prio {
                                node_deflection +=
                                    port_position_y_a(&other_node, &other_port) - port_pos;
                                edge_weight_sum += 1;
                            }
                        }
                    }
                }

                if incoming {
                    let incoming_edges = port.lock().incoming_edges().clone();
                    for edge in incoming_edges {
                        let other_port = edge.lock().source();
                        let Some(other_port) = other_port else {
                            continue;
                        };
                        let other_node = other_port.lock().node();
                        let Some(other_node) = other_node else {
                            continue;
                        };
                        let other_segment = node_id(&other_node).max(0) as usize;
                        if other_segment != segment_index {
                            let other_prio = {
                                let node_guard = other_node.lock();
                                let (input, output) = node_guard.linear_segment_priorities();
                                input.max(output)
                            };
                            let prio = {
                                let edge_guard = edge.lock();
                                edge_guard
                                    .get_property(LayeredOptions::PRIORITY_STRAIGHTNESS)
                                    .unwrap_or(0)
                            };
                            if prio >= min_prio && prio >= other_prio {
                                node_deflection +=
                                    port_position_y_a(&other_node, &other_port) - port_pos;
                                edge_weight_sum += 1;
                            }
                        }
                    }
                }
            }

            if edge_weight_sum > 0 {
                segment_deflection += node_deflection / edge_weight_sum as f64;
                node_weight_sum += 1;
            }
        }

        if node_weight_sum > 0 {
            (
                deflection_dampening * segment_deflection / node_weight_sum as f64,
                node_weight_sum,
            )
        } else {
            (0.0, 0)
        }
    }

    fn merge_regions(
        &mut self,
        topology: &DeflectionTopology,
        node_spacing: f64,
        parents: &mut [u32],
        region_sizes: &mut [u32],
    ) -> bool {
        let threshold = 0.0001 * node_spacing;
        let mut changed = false;
        for layer_index in 0..topology.region_layer_offsets.len() - 1 {
            let start = topology.region_layer_offsets[layer_index] as usize;
            let end = topology.region_layer_offsets[layer_index + 1] as usize;
            if start == end {
                continue;
            }
            let mut region1 =
                region_index(parents, topology.region_neighbors[start].segment1 as usize);
            for neighbor in &topology.region_neighbors[start..end] {
                let node1 = neighbor.node1 as usize;
                let node2 = neighbor.node2 as usize;
                let mut region2 = region_index(parents, neighbor.segment2 as usize);
                if region1 != region2 {
                    let node1_extent = topology.node_y[node1]
                        + topology.node_size_y[node1]
                        + topology.node_margin_bottom[node1]
                        + self.linear_segments[region1].deflection
                        + neighbor.spacing;
                    let node2_extent = topology.node_y[node2] - topology.node_margin_top[node2]
                        + self.linear_segments[region2].deflection;
                    if node1_extent > node2_extent + threshold {
                        let weight_sum = self.linear_segments[region1].weight
                            + self.linear_segments[region2].weight;
                        if weight_sum > 0 {
                            let new_deflection = (self.linear_segments[region2].weight as f64
                                * self.linear_segments[region2].deflection
                                + self.linear_segments[region1].weight as f64
                                    * self.linear_segments[region1].deflection)
                                / weight_sum as f64;
                            let (new_root, old_root) =
                                if region_sizes[region1] < region_sizes[region2] {
                                    (region2, region1)
                                } else {
                                    (region1, region2)
                                };
                            self.linear_segments[new_root].deflection = new_deflection;
                            self.linear_segments[new_root].weight = weight_sum;
                            region_sizes[new_root] += region_sizes[old_root];
                            parents[old_root] = new_root as u32;
                            region2 = new_root;
                            changed = true;
                        }
                    }
                }
                region1 = region2;
            }
        }
        changed
    }

    #[cfg(test)]
    #[allow(dead_code, clippy::needless_borrow)]
    fn merge_regions_reference(
        &mut self,
        layer_nodes: &[Vec<LNodeRef>],
        layer_segment_ids: &[Vec<usize>],
        node_spacing: f64,
        spacings: &Spacings,
        parents: &mut [u32],
        region_sizes: &mut [u32],
    ) -> bool {
        let threshold = 0.0001 * node_spacing;

        let mut changed = false;
        for (nodes, segment_ids) in layer_nodes.iter().zip(layer_segment_ids) {
            if nodes.is_empty() {
                continue;
            }
            let mut node1 = &nodes[0];
            let mut region1 = region_index(parents, segment_ids[0]);
            for (index, node2) in nodes.iter().enumerate().skip(1) {
                let mut region2 = region_index(parents, segment_ids[index]);
                if region1 != region2 {
                    let spacing = spacings.get_vertical_spacing(&node1, &node2);
                    let node1_extent = node_position_y(&node1)
                        + node_size_y_a(&node1)
                        + node_margin_bottom_a(&node1)
                        + self.linear_segments[region1].deflection
                        + spacing;
                    let node2_extent = node_position_y(&node2) - node_margin_top_a(&node2)
                        + self.linear_segments[region2].deflection;
                    if node1_extent > node2_extent + threshold {
                        let weight_sum = self.linear_segments[region1].weight
                            + self.linear_segments[region2].weight;
                        if weight_sum > 0 {
                            let new_deflection = (self.linear_segments[region2].weight as f64
                                * self.linear_segments[region2].deflection
                                + self.linear_segments[region1].weight as f64
                                    * self.linear_segments[region1].deflection)
                                / weight_sum as f64;
                            // Keep the same combined deflection and weight, but avoid
                            // degenerate parent chains by linking the smaller root.
                            let (new_root, old_root) =
                                if region_sizes[region1] < region_sizes[region2] {
                                    (region2, region1)
                                } else {
                                    (region1, region2)
                                };
                            self.linear_segments[new_root].deflection = new_deflection;
                            self.linear_segments[new_root].weight = weight_sum;
                            region_sizes[new_root] += region_sizes[old_root];
                            parents[old_root] = new_root as u32;
                            region2 = new_root;
                            changed = true;
                        }
                    }
                }
                node1 = node2;
                region1 = region2;
            }
        }

        changed
    }

    fn post_process(&mut self, graph: &mut LGraph) {
        let spacings = self
            .spacings
            .as_ref()
            .expect("spacings required for post processing");
        let mut layer_nodes = FxHashMap::default();
        let mut node_indices = FxHashMap::default();
        for layer in graph.layers() {
            let nodes = layer.lock().nodes().clone();
            for (index, node) in nodes.iter().enumerate() {
                node_indices.insert(Arc::as_ptr(node) as usize, index as u32);
            }
            layer_nodes.insert(Arc::as_ptr(layer) as usize, nodes);
        }

        let empty_layer = Vec::new();
        for segment in &self.linear_segments {
            // Java starts the three minimums at `Integer.MAX_VALUE`.
            let mut min_room_above = f64::from(i32::MAX);
            let mut min_room_below = f64::from(i32::MAX);

            for node in &segment.nodes {
                let index = node_indices
                    .get(&(Arc::as_ptr(node) as usize))
                    .copied()
                    .unwrap_or(0) as usize;
                let layer_nodes = node
                    .lock()
                    .layer()
                    .and_then(|layer| layer_nodes.get(&(Arc::as_ptr(&layer) as usize)))
                    .unwrap_or(&empty_layer);

                let room_above = if index > 0 && index <= layer_nodes.len() {
                    let neighbor = &layer_nodes[index - 1];
                    let spacing = spacings.get_vertical_spacing(node, neighbor);
                    node_position_y(node)
                        - node_margin_top_a(node)
                        - (node_position_y(neighbor)
                            + node_size_y_a(neighbor)
                            + node_margin_bottom_a(neighbor)
                            + spacing)
                } else {
                    node_position_y(node) - node_margin_top_a(node)
                };
                min_room_above = min_room_above.min(room_above);

                let room_below = if index + 1 < layer_nodes.len() {
                    let neighbor = &layer_nodes[index + 1];
                    let spacing = spacings.get_vertical_spacing(node, neighbor);
                    node_position_y(neighbor)
                        - node_margin_top_a(neighbor)
                        - (node_position_y(node)
                            + node_size_y_a(node)
                            + node_margin_bottom_a(node)
                            + spacing)
                } else {
                    2.0 * node_position_y(node)
                };
                min_room_below = min_room_below.min(room_below);
            }

            let mut min_displacement = f64::from(i32::MAX);
            let mut found_place = false;

            if let Some(first_node) = segment.nodes.first() {
                let ports = first_node.lock().ports().clone();
                for target in ports {
                    let pos = port_position_y_a(first_node, &target);
                    let incoming = target.lock().incoming_edges().clone();
                    for edge in incoming {
                        let source = edge.lock().source();
                        let Some(source) = source else {
                            continue;
                        };
                        let other_node = source.lock().node();
                        let Some(other_node) = other_node else {
                            continue;
                        };
                        let d = port_position_y_a(&other_node, &source) - pos;
                        if d.abs() < min_displacement.abs()
                            && d.abs()
                                < if d < 0.0 {
                                    min_room_above
                                } else {
                                    min_room_below
                                }
                        {
                            min_displacement = d;
                            found_place = true;
                        }
                    }
                }
            }

            if let Some(last_node) = segment.nodes.last() {
                let ports = last_node.lock().ports().clone();
                for source in ports {
                    let pos = port_position_y_a(last_node, &source);
                    let outgoing = source.lock().outgoing_edges().clone();
                    for edge in outgoing {
                        let target = edge.lock().target();
                        let Some(target) = target else {
                            continue;
                        };
                        let other_node = target.lock().node();
                        let Some(other_node) = other_node else {
                            continue;
                        };
                        let d = port_position_y_a(&other_node, &target) - pos;
                        if d.abs() < min_displacement.abs()
                            && d.abs()
                                < if d < 0.0 {
                                    min_room_above
                                } else {
                                    min_room_below
                                }
                        {
                            min_displacement = d;
                            found_place = true;
                        }
                    }
                }
            }

            if found_place && min_displacement != 0.0 {
                for node in &segment.nodes {
                    {
                        let mut node_guard = node.lock();
                        node_guard.shape().position().y += min_displacement;
                    }
                }
            }
        }
    }
}

impl Default for LinearSegmentsNodePlacer {
    fn default() -> Self {
        Self::new()
    }
}

impl ILayoutPhase<LayeredPhases, LGraph> for LinearSegmentsNodePlacer {
    fn process(&mut self, graph: &mut LGraph, monitor: &mut dyn IElkProgressMonitor) {
        monitor.begin("Linear segments node placement", 1.0);

        let spacings = graph
            .get_property(InternalProperties::SPACINGS)
            .unwrap_or_else(|| panic!("Missing spacings configuration for linear segments"));
        self.spacings = Some(spacings);

        let trace =
            org_eclipse_elk_core::org::eclipse::elk::core::util::elk_trace::ElkTrace::global()
                .phase_timing;
        let mut step = trace.then(std::time::Instant::now);
        self.sort_linear_segments(graph, monitor);
        if trace {
            eprintln!(
                "linear_segments_sort_ms: {}",
                step.unwrap().elapsed().as_millis()
            );
        }
        step = trace.then(std::time::Instant::now);
        self.create_unbalanced_placement(graph);
        if trace {
            eprintln!(
                "linear_segments_unbalanced_ms: {}",
                step.unwrap().elapsed().as_millis()
            );
        }
        step = trace.then(std::time::Instant::now);
        self.balance_placement(graph);
        if trace {
            eprintln!(
                "linear_segments_balance_ms: {}",
                step.unwrap().elapsed().as_millis()
            );
        }
        step = trace.then(std::time::Instant::now);
        self.post_process(graph);
        if trace {
            eprintln!(
                "linear_segments_post_process_ms: {}",
                step.unwrap().elapsed().as_millis()
            );
        }

        self.linear_segments.clear();
        self.spacings = None;
        monitor.done();
    }

    fn get_layout_processor_configuration(
        &self,
        graph: &LGraph,
    ) -> Option<LayoutProcessorConfiguration<LayeredPhases, LGraph>> {
        if graph
            .get_property(InternalProperties::GRAPH_PROPERTIES)
            .is_some_and(|props| props.contains(&GraphProperties::ExternalPorts))
        {
            Some(LayoutProcessorConfiguration::create_from(
                &HIERARCHY_PROCESSING_ADDITIONS,
            ))
        } else {
            None
        }
    }
}

fn region_index(parents: &mut [u32], index: usize) -> usize {
    // Find the root first, then compress every link traversed from the requested segment.
    let mut root = index;
    while parents[root] as usize != root {
        root = parents[root] as usize;
    }
    let mut current = index;
    while parents[current] as usize != current {
        let next = parents[current] as usize;
        parents[current] = root as u32;
        current = next;
    }
    root
}

fn node_id(node: &LNodeRef) -> i32 {
    let mut node_guard = node.lock();
    node_guard.shape().graph_element().id
}

fn set_node_id(node: &LNodeRef, value: i32) {
    {
        let mut node_guard = node.lock();
        node_guard.shape().graph_element().id = value;
    }
}

/// Java `node.getLayer().getIndex()`: the place of the node's layer in the list of layers.
/// The id of a layer is not that place: only some crossing minimizers write it, and
/// `crossingMinimization.strategy: NONE` without greedy switch leaves it at zero.
struct LayerPositions {
    by_layer: FxHashMap<usize, usize>,
    count: usize,
}

impl LayerPositions {
    fn new(layers: &[LayerRef]) -> Self {
        let by_layer = layers
            .iter()
            .enumerate()
            .map(|(index, layer)| (Arc::as_ptr(layer) as usize, index))
            .collect();
        LayerPositions {
            by_layer,
            count: layers.len(),
        }
    }

    /// The place of the node's layer, or the number of layers for a node without one.
    fn index_of(&self, node: &LNodeRef) -> usize {
        node.lock()
            .layer()
            .and_then(|layer| self.by_layer.get(&(Arc::as_ptr(&layer) as usize)).copied())
            .unwrap_or(self.count)
    }
}

/// Java `node.getLayer() != targetNode.getLayer()`, negated.
fn same_layer(first: &LNodeRef, second: &LNodeRef) -> bool {
    let first_layer = first.lock().layer();
    let second_layer = second.lock().layer();
    match (first_layer, second_layer) {
        (Some(first_layer), Some(second_layer)) => Arc::ptr_eq(&first_layer, &second_layer),
        (None, None) => true,
        _ => false,
    }
}

fn node_position_y(node: &LNodeRef) -> f64 {
    node.lock().shape().position_ref().y
}

fn node_size_y_a(node: &LNodeRef) -> f64 {
    node.lock().shape().size_ref().y
}

fn node_margin_top_a(node: &LNodeRef) -> f64 {
    node.lock().margin().top
}

fn node_margin_bottom_a(node: &LNodeRef) -> f64 {
    node.lock().margin().bottom
}

fn port_position_y_a(node: &LNodeRef, port: &LPortRef) -> f64 {
    let node_pos = node_position_y(node);
    let mut port_guard = port.lock();
    node_pos + port_guard.shape().position_ref().y + port_guard.anchor_ref().y
}

#[cfg(test)]
mod tests {
    use super::region_index;

    #[test]
    fn region_index_compresses_the_whole_parent_chain() {
        let mut parents = vec![0, 0, 1, 2, 3, 4];

        let last = parents.len() - 1;
        assert_eq!(region_index(&mut parents, last), 0);
        assert!(parents[1..].iter().all(|parent| *parent == 0));
        assert_eq!(region_index(&mut parents, 0), 0);
        assert_eq!(parents[0], 0);
    }
}
