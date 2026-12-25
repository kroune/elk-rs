use std::collections::VecDeque;

use org_eclipse_elk_core::org::eclipse::elk::core::math::kvector::KVector;
use org_eclipse_elk_core::org::eclipse::elk::core::options::alignment::Alignment;
use org_eclipse_elk_core::org::eclipse::elk::core::options::port_side::PortSide;
use org_eclipse_elk_core::org::eclipse::elk::core::util::java_math::java_min;

use super::*;

fn place_original_ports(compact: &mut CompactGraph, graph: &mut LGraph) {
    let port_spacing = graph
        .get_property(CoreOptions::SPACING_PORT_PORT)
        .unwrap_or(0.0);
    for node in 0..compact.nodes.len() {
        if compact.nodes[node].is_long_edge() {
            continue;
        }
        for side in [PortSide::East, PortSide::West] {
            let mut ports: Vec<u32> = compact
                .ports_of(node)
                .iter()
                .copied()
                .filter(|&port| compact.ports[port as usize].side == side)
                .collect();
            if ports.is_empty() {
                continue;
            }
            if side == PortSide::West {
                ports.reverse();
            }
            let count = ports.len();
            let available = compact.nodes[node].size.y;
            let mut current;
            let mut between = port_spacing;
            if count == 1 {
                current = available / 2.0;
            } else {
                let placement_size = (count - 1) as f64 * port_spacing + 2.0 * port_spacing;
                if available < placement_size {
                    between += (available - placement_size) / (count + 1) as f64;
                    current = between;
                } else {
                    let additional = (available - placement_size) / (count + 1) as f64;
                    between += additional.max(0.0);
                    current = between;
                }
            }
            for port in ports {
                let data = &mut compact.ports[port as usize];
                data.position.x = if side == PortSide::East {
                    compact.nodes[node].size.x
                } else {
                    0.0
                };
                data.position.y = current;
                current += between;
            }
        }
    }
}

#[derive(Clone)]
struct LinearSegment {
    nodes: Vec<u32>,
    id: usize,
    index_in_last_layer: isize,
    last_layer: isize,
    deflection: f64,
    weight: i32,
    node_type: NodeType,
}

impl LinearSegment {
    fn new(id: usize) -> Self {
        Self {
            nodes: Vec::new(),
            id,
            index_in_last_layer: -1,
            last_layer: -1,
            deflection: 0.0,
            weight: 0,
            node_type: NodeType::Normal,
        }
    }

    fn split(&mut self, node: u32, new_id: usize, segment_ids: &mut [i32]) -> Self {
        let node_index = self
            .nodes
            .iter()
            .position(|&candidate| candidate == node)
            .unwrap_or(0);
        let new_nodes = self.nodes.split_off(node_index);
        for &moved in &new_nodes {
            segment_ids[moved as usize] = new_id as i32;
        }
        let mut segment = Self::new(new_id);
        segment.nodes = new_nodes;
        segment.node_type = self.node_type;
        segment
    }
}

pub(super) fn linear_segments(compact: &mut CompactGraph, graph: &mut LGraph) {
    place_original_ports(compact, graph);
    let spacings = graph
        .get_property(InternalProperties::SPACINGS)
        .expect("missing spacings for compact linear segments");
    let (mut segments, segment_ids, input_priorities, output_priorities) = sort_segments(compact);
    create_unbalanced(
        compact,
        &segments,
        graph
            .get_property(LayeredOptions::SPACING_EDGE_EDGE)
            .unwrap_or(0.0),
        &spacings,
    );
    balance(
        compact,
        graph,
        &mut segments,
        &segment_ids,
        &input_priorities,
        &output_priorities,
        &spacings,
    );
    post_process(compact, &segments, &spacings);
}

fn sort_segments(compact: &CompactGraph) -> (Vec<LinearSegment>, Vec<i32>, Vec<i32>, Vec<i32>) {
    let mut segment_ids = vec![-1i32; compact.nodes.len()];
    let mut input_priorities = vec![i32::MIN; compact.nodes.len()];
    let mut output_priorities = vec![i32::MIN; compact.nodes.len()];
    for node in 0..compact.nodes.len() {
        for &port in compact.ports_of(node) {
            for &edge in compact.incoming(port) {
                input_priorities[node] =
                    input_priorities[node].max(compact.edges[edge as usize].priority);
            }
            for &edge in compact.outgoing(port) {
                output_priorities[node] =
                    output_priorities[node].max(compact.edges[edge as usize].priority);
            }
        }
    }

    let mut segments = Vec::new();
    for layer in &compact.layers {
        for &node in layer {
            if segment_ids[node as usize] < 0 {
                let mut segment = LinearSegment::new(segments.len());
                fill_segment(compact, node, &mut segment, &mut segment_ids);
                segments.push(segment);
            }
        }
    }

    let mut outgoing: Vec<Vec<usize>> = vec![Vec::new(); segments.len()];
    let mut incoming_count = vec![0i32; segments.len()];
    create_segment_dependencies(
        compact,
        &mut segments,
        &mut segment_ids,
        &mut outgoing,
        &mut incoming_count,
    );
    let mut no_incoming = VecDeque::new();
    for (index, &count) in incoming_count.iter().enumerate() {
        if count == 0 {
            no_incoming.push_back(index);
        }
    }
    let mut ranks = vec![0usize; segments.len()];
    let mut next_rank = 0;
    while let Some(index) = no_incoming.pop_front() {
        let id = segments[index].id;
        ranks[id] = next_rank;
        next_rank += 1;
        let targets = std::mem::take(&mut outgoing[index]);
        for target in targets {
            if incoming_count[target] > 0 {
                incoming_count[target] -= 1;
                if incoming_count[target] == 0 {
                    no_incoming.push_back(target);
                }
            }
        }
    }
    let mut ranked = vec![LinearSegment::new(0); segments.len()];
    for mut segment in segments {
        let rank = ranks[segment.id];
        segment.id = rank;
        for &node in &segment.nodes {
            segment_ids[node as usize] = rank as i32;
        }
        ranked[rank] = segment;
    }
    (ranked, segment_ids, input_priorities, output_priorities)
}

fn fill_segment(
    compact: &CompactGraph,
    root: u32,
    segment: &mut LinearSegment,
    segment_ids: &mut [i32],
) {
    let mut pending = vec![root];
    'node_walk: while let Some(node) = pending.pop() {
        if segment_ids[node as usize] >= 0 {
            continue;
        }
        segment_ids[node as usize] = segment.id as i32;
        segment.nodes.push(node);
        let node_type = compact.nodes[node as usize].node_type;
        segment.node_type = node_type;
        if matches!(node_type, NodeType::LongEdge | NodeType::NorthSouthPort) {
            for &port in compact.ports_of(node as usize) {
                for &edge in compact.outgoing(port) {
                    let target_port = compact.edges[edge as usize].target;
                    let target = compact.ports[target_port as usize].owner;
                    let target_type = compact.nodes[target as usize].node_type;
                    if compact.nodes[node as usize].layer != compact.nodes[target as usize].layer
                        && matches!(target_type, NodeType::LongEdge | NodeType::NorthSouthPort)
                        && segment_ids[target as usize] < 0
                    {
                        pending.clear();
                        pending.push(target);
                        continue 'node_walk;
                    }
                }
            }
        }
    }
}

fn create_segment_dependencies(
    compact: &CompactGraph,
    segments: &mut Vec<LinearSegment>,
    segment_ids: &mut [i32],
    outgoing: &mut Vec<Vec<usize>>,
    incoming_count: &mut Vec<i32>,
) {
    let mut next_id = segments.len();
    for (layer_index, layer) in compact.layers.iter().enumerate() {
        if layer.is_empty() {
            continue;
        }
        let mut split_at = vec![false; layer.len()];
        let mut min_previous_indices = vec![isize::MAX; layer_index + 1];
        for index in (0..layer.len()).rev() {
            let segment_id = segment_ids[layer[index] as usize].max(0) as usize;
            let segment = &segments[segment_id];
            if segment.last_layer >= 0 && segment.index_in_last_layer >= 0 {
                let last_layer = segment.last_layer as usize;
                split_at[index] = min_previous_indices[last_layer] < segment.index_in_last_layer;
                min_previous_indices[last_layer] =
                    min_previous_indices[last_layer].min(segment.index_in_last_layer);
            }
        }

        let mut previous_node = None;
        for index in 0..layer.len() {
            let node = layer[index];
            let mut current = segment_ids[node as usize].max(0) as usize;
            if split_at[index] {
                if let Some(previous) = previous_node {
                    let previous_id = segment_ids[previous as usize].max(0) as usize;
                    incoming_count[current] -= 1;
                    if let Some(position) = outgoing[previous_id]
                        .iter()
                        .position(|&candidate| candidate == current)
                    {
                        outgoing[previous_id].remove(position);
                    }
                }
                let new_segment = segments[current].split(node, next_id, segment_ids);
                segments.push(new_segment);
                outgoing.push(Vec::new());
                incoming_count.push(if previous_node.is_some() { 1 } else { 0 });
                if let Some(previous) = previous_node {
                    let previous_id = segment_ids[previous as usize].max(0) as usize;
                    outgoing[previous_id].push(next_id);
                }
                current = next_id;
                next_id += 1;
            }
            if index + 1 < layer.len() {
                let next = segment_ids[layer[index + 1] as usize].max(0) as usize;
                outgoing[current].push(next);
                incoming_count[next] += 1;
            }
            let segment = &mut segments[current];
            segment.last_layer = layer_index as isize;
            segment.index_in_last_layer = index as isize;
            previous_node = Some(node);
        }
    }
}

fn create_unbalanced(
    compact: &mut CompactGraph,
    segments: &[LinearSegment],
    initial_spacing: f64,
    spacings: &crate::org::eclipse::elk::alg::layered::options::Spacings,
) {
    let mut recent = vec![None; compact.layers.len()];
    let mut layer_sizes = vec![0.0; compact.layers.len()];
    for segment in segments {
        let mut uppermost = 0.0f64;
        for &node in &segment.nodes {
            let layer = compact.nodes[node as usize].layer as usize;
            let spacing = match recent[layer] {
                Some(previous) => spacings.get_vertical_spacing_for_types(
                    compact.nodes[previous as usize].node_type,
                    compact.nodes[node as usize].node_type,
                ),
                None => initial_spacing,
            };
            uppermost = uppermost.max(layer_sizes[layer] + spacing);
        }
        for &node in &segment.nodes {
            let layer = compact.nodes[node as usize].layer as usize;
            let node_data = &mut compact.nodes[node as usize];
            node_data.position.y = uppermost + node_data.margin.top;
            layer_sizes[layer] =
                uppermost + node_data.margin.top + node_data.size.y + node_data.margin.bottom;
            recent[layer] = Some(node);
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct DeflectionEdge {
    other_node: u32,
    priority: i32,
    outgoing: bool,
    own_port_y: f64,
    other_port_y: f64,
}

#[derive(Clone, Copy, Debug)]
struct RegionNeighbor {
    node1: u32,
    node2: u32,
    segment1: u32,
    segment2: u32,
    spacing: f64,
}

fn balance(
    compact: &mut CompactGraph,
    graph: &mut LGraph,
    segments: &mut [LinearSegment],
    segment_ids: &[i32],
    input_priorities: &[i32],
    output_priorities: &[i32],
    spacings: &crate::org::eclipse::elk::alg::layered::options::Spacings,
) {
    let (edge_offsets, edges) = build_deflection_edges(compact, segments, segment_ids);
    let (layer_offsets, neighbors) = build_region_neighbors(compact, segment_ids, spacings);
    let dampening = graph
        .get_property(LayeredOptions::NODE_PLACEMENT_LINEAR_SEGMENTS_DEFLECTION_DAMPENING)
        .unwrap_or(0.0);
    let thoroughness = graph
        .get_property(LayeredOptions::THOROUGHNESS)
        .unwrap_or(1);
    let threshold = 20.0 / thoroughness as f64;
    let collision_threshold = 0.0001
        * graph
            .get_property(LayeredOptions::SPACING_NODE_NODE)
            .unwrap_or(0.0);
    let mut pendulum_iters = 4;
    let mut final_iters = 3;
    let mut ready = false;
    let mut forward_pendulum = true;
    let mut rubber = false;
    let mut last_total = f64::from(i32::MAX);

    loop {
        let incoming = rubber || forward_pendulum;
        let outgoing = rubber || !forward_pendulum;
        let mut total = 0.0;
        let mut parents: Vec<u32> = (0..segments.len() as u32).collect();
        let mut region_sizes = vec![1u32; segments.len()];
        for segment in segments.iter_mut() {
            let (deflection, weight) = compute_deflection(
                compact,
                &edge_offsets,
                &edges,
                &segment.nodes,
                incoming,
                outgoing,
                dampening,
                input_priorities,
                output_priorities,
            );
            segment.deflection = deflection;
            segment.weight = weight;
            total += deflection.abs();
        }
        while merge_regions(
            compact,
            segments,
            &layer_offsets,
            &neighbors,
            collision_threshold,
            &mut parents,
            &mut region_sizes,
        ) {}
        for (index, segment) in segments.iter().enumerate() {
            let region = region_index(&mut parents, index);
            let deflection = segments[region].deflection;
            if deflection != 0.0 {
                for &node in &segment.nodes {
                    compact.nodes[node as usize].position.y += deflection;
                }
            }
        }

        if !rubber {
            pendulum_iters -= 1;
            if pendulum_iters <= 0 && (total < last_total || -pendulum_iters > thoroughness) {
                rubber = true;
                last_total = f64::from(i32::MAX);
            } else {
                forward_pendulum = !forward_pendulum;
                last_total = total;
            }
        } else {
            ready = total >= last_total || last_total - total < threshold;
            last_total = total;
            if ready {
                final_iters -= 1;
            }
        }
        if ready && final_iters <= 0 {
            break;
        }
    }
}

fn visit_deflection_edges(
    compact: &CompactGraph,
    segments: &[LinearSegment],
    segment_ids: &[i32],
    mut visit: impl FnMut(u32, DeflectionEdge),
) {
    for segment in segments {
        for &node in &segment.nodes {
            for &port in compact.ports_of(node as usize) {
                let own_port_y = port_y_parts(compact, port);
                for &edge_index in compact.outgoing(port).iter().chain(compact.incoming(port)) {
                    let edge = compact.edges[edge_index as usize];
                    let outgoing = compact.outgoing(port).contains(&edge_index);
                    let other_port = if outgoing { edge.target } else { edge.source };
                    let other_node = compact.ports[other_port as usize].owner;
                    if segment_ids[other_node as usize] == segment_ids[node as usize] {
                        continue;
                    }
                    let other_port_y = port_y_parts(compact, other_port);
                    visit(
                        node,
                        DeflectionEdge {
                            other_node,
                            priority: edge.priority,
                            outgoing,
                            own_port_y,
                            other_port_y,
                        },
                    );
                }
            }
        }
    }
}

fn build_deflection_edges(
    compact: &CompactGraph,
    segments: &[LinearSegment],
    segment_ids: &[i32],
) -> (Vec<u32>, Vec<DeflectionEdge>) {
    let mut counts = vec![0usize; compact.nodes.len()];
    visit_deflection_edges(compact, segments, segment_ids, |node, _edge| {
        counts[node as usize] += 1
    });
    let mut offsets = Vec::with_capacity(counts.len() + 1);
    offsets.push(0u32);
    for count in counts {
        offsets.push(offsets.last().unwrap() + count as u32);
    }
    let mut edges = vec![
        DeflectionEdge {
            other_node: 0,
            priority: 0,
            outgoing: false,
            own_port_y: 0.0,
            other_port_y: 0.0,
        };
        offsets.last().copied().unwrap() as usize
    ];
    let mut cursors = offsets[..offsets.len() - 1].to_vec();
    visit_deflection_edges(compact, segments, segment_ids, |node, edge| {
        let cursor = &mut cursors[node as usize];
        edges[*cursor as usize] = edge;
        *cursor += 1;
    });
    (offsets, edges)
}

fn build_region_neighbors(
    compact: &CompactGraph,
    segment_ids: &[i32],
    spacings: &crate::org::eclipse::elk::alg::layered::options::Spacings,
) -> (Vec<u32>, Vec<RegionNeighbor>) {
    let mut offsets = Vec::with_capacity(compact.layers.len() + 1);
    let mut neighbors = Vec::new();
    for layer in &compact.layers {
        offsets.push(neighbors.len() as u32);
        for pair in layer.windows(2) {
            let node1 = pair[0];
            let node2 = pair[1];
            let segment1 = segment_ids[node1 as usize].max(0) as u32;
            let segment2 = segment_ids[node2 as usize].max(0) as u32;
            if segment1 != segment2 {
                neighbors.push(RegionNeighbor {
                    node1,
                    node2,
                    segment1,
                    segment2,
                    spacing: spacings.get_vertical_spacing_for_types(
                        compact.nodes[node1 as usize].node_type,
                        compact.nodes[node2 as usize].node_type,
                    ),
                });
            }
        }
    }
    offsets.push(neighbors.len() as u32);
    (offsets, neighbors)
}

#[allow(clippy::too_many_arguments)]
fn compute_deflection(
    compact: &CompactGraph,
    offsets: &[u32],
    edges: &[DeflectionEdge],
    segment_nodes: &[u32],
    incoming: bool,
    outgoing: bool,
    dampening: f64,
    input_priorities: &[i32],
    output_priorities: &[i32],
) -> (f64, i32) {
    let mut segment_deflection = 0.0;
    let mut node_weight_sum = 0;
    for &node in segment_nodes {
        let input = if incoming {
            input_priorities[node as usize]
        } else {
            i32::MIN
        };
        let output = if outgoing {
            output_priorities[node as usize]
        } else {
            i32::MIN
        };
        let minimum = input.max(output);
        let own_y = compact.nodes[node as usize].position.y;
        let mut node_deflection = 0.0;
        let mut edge_weight_sum = 0;
        for edge in &edges[offsets[node as usize] as usize..offsets[node as usize + 1] as usize] {
            if (edge.outgoing && !outgoing) || (!edge.outgoing && !incoming) {
                continue;
            }
            let other = edge.other_node as usize;
            let other_priority = input_priorities[other].max(output_priorities[other]);
            if edge.priority >= minimum && edge.priority >= other_priority {
                let other_position = (compact.nodes[other].position.y + edge.other_port_y) + 0.0;
                let port_position = (own_y + edge.own_port_y) + 0.0;
                node_deflection += other_position - port_position;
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
            dampening * segment_deflection / node_weight_sum as f64,
            node_weight_sum,
        )
    } else {
        (0.0, 0)
    }
}

fn merge_regions(
    compact: &CompactGraph,
    segments: &mut [LinearSegment],
    layer_offsets: &[u32],
    neighbors: &[RegionNeighbor],
    threshold: f64,
    parents: &mut [u32],
    region_sizes: &mut [u32],
) -> bool {
    let mut changed = false;
    for layer in 0..layer_offsets.len() - 1 {
        let start = layer_offsets[layer] as usize;
        let end = layer_offsets[layer + 1] as usize;
        if start == end {
            continue;
        }
        let mut region1 = region_index(parents, neighbors[start].segment1 as usize);
        for neighbor in &neighbors[start..end] {
            let node1 = neighbor.node1 as usize;
            let node2 = neighbor.node2 as usize;
            let mut region2 = region_index(parents, neighbor.segment2 as usize);
            if region1 != region2 {
                let node1_extent = compact.nodes[node1].position.y
                    + compact.nodes[node1].size.y
                    + compact.nodes[node1].margin.bottom
                    + segments[region1].deflection
                    + neighbor.spacing;
                let node2_extent = compact.nodes[node2].position.y
                    - compact.nodes[node2].margin.top
                    + segments[region2].deflection;
                if node1_extent > node2_extent + threshold {
                    let weight_sum = segments[region1].weight + segments[region2].weight;
                    if weight_sum > 0 {
                        let new_deflection = (segments[region2].weight as f64
                            * segments[region2].deflection
                            + segments[region1].weight as f64 * segments[region1].deflection)
                            / weight_sum as f64;
                        let (new_root, old_root) = if region_sizes[region1] < region_sizes[region2]
                        {
                            (region2, region1)
                        } else {
                            (region1, region2)
                        };
                        segments[new_root].deflection = new_deflection;
                        segments[new_root].weight = weight_sum;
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

fn post_process(
    compact: &mut CompactGraph,
    segments: &[LinearSegment],
    spacings: &crate::org::eclipse::elk::alg::layered::options::Spacings,
) {
    let mut index_in_layer = vec![0usize; compact.nodes.len()];
    for layer in &compact.layers {
        for (index, &node) in layer.iter().enumerate() {
            index_in_layer[node as usize] = index;
        }
    }
    for segment in segments {
        let mut min_above = f64::from(i32::MAX);
        let mut min_below = f64::from(i32::MAX);
        for &node in &segment.nodes {
            let layer = compact.nodes[node as usize].layer as usize;
            let index = index_in_layer[node as usize];
            let layer_nodes = &compact.layers[layer];
            let above = if index > 0 {
                let neighbor = layer_nodes[index - 1];
                let spacing = spacings.get_vertical_spacing_for_types(
                    compact.nodes[node as usize].node_type,
                    compact.nodes[neighbor as usize].node_type,
                );
                compact.nodes[node as usize].position.y
                    - compact.nodes[node as usize].margin.top
                    - (compact.nodes[neighbor as usize].position.y
                        + compact.nodes[neighbor as usize].size.y
                        + compact.nodes[neighbor as usize].margin.bottom
                        + spacing)
            } else {
                compact.nodes[node as usize].position.y - compact.nodes[node as usize].margin.top
            };
            min_above = min_above.min(above);
            let below = if index + 1 < layer_nodes.len() {
                let neighbor = layer_nodes[index + 1];
                let spacing = spacings.get_vertical_spacing_for_types(
                    compact.nodes[node as usize].node_type,
                    compact.nodes[neighbor as usize].node_type,
                );
                compact.nodes[neighbor as usize].position.y
                    - compact.nodes[neighbor as usize].margin.top
                    - (compact.nodes[node as usize].position.y
                        + compact.nodes[node as usize].size.y
                        + compact.nodes[node as usize].margin.bottom
                        + spacing)
            } else {
                2.0 * compact.nodes[node as usize].position.y
            };
            min_below = min_below.min(below);
        }

        let mut displacement = f64::from(i32::MAX);
        let mut found = false;
        if let Some(&first) = segment.nodes.first() {
            for &port in compact.ports_of(first as usize) {
                let position = absolute_port_y(compact, port);
                for &edge in compact.incoming(port) {
                    let source = compact.edges[edge as usize].source;
                    let difference = absolute_port_y(compact, source) - position;
                    if difference.abs() < displacement.abs()
                        && difference.abs()
                            < if difference < 0.0 {
                                min_above
                            } else {
                                min_below
                            }
                    {
                        displacement = difference;
                        found = true;
                    }
                }
            }
        }
        if let Some(&last) = segment.nodes.last() {
            for &port in compact.ports_of(last as usize) {
                let position = absolute_port_y(compact, port);
                for &edge in compact.outgoing(port) {
                    let target = compact.edges[edge as usize].target;
                    let difference = absolute_port_y(compact, target) - position;
                    if difference.abs() < displacement.abs()
                        && difference.abs()
                            < if difference < 0.0 {
                                min_above
                            } else {
                                min_below
                            }
                    {
                        displacement = difference;
                        found = true;
                    }
                }
            }
        }
        if found && displacement != 0.0 {
            for &node in &segment.nodes {
                compact.nodes[node as usize].position.y += displacement;
            }
        }
    }
}

fn port_y_parts(compact: &CompactGraph, port: u32) -> f64 {
    compact.ports[port as usize].position.y
}

fn absolute_port_y(compact: &CompactGraph, port: u32) -> f64 {
    let node = compact.ports[port as usize].owner;
    (compact.nodes[node as usize].position.y + compact.ports[port as usize].position.y) + 0.0
}

fn region_index(parents: &mut [u32], index: usize) -> usize {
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

pub(super) fn finish_geometry(compact: &mut CompactGraph, graph: &mut LGraph) {
    let mut min_y = f64::INFINITY;
    let mut max_y = f64::NEG_INFINITY;
    for (layer_index, layer) in compact.layers.iter().enumerate() {
        if layer.is_empty() {
            *graph.layers()[layer_index].lock().size() = KVector::new();
            continue;
        }
        let mut width = 0.0f64;
        for &node in layer {
            let data = &compact.nodes[node as usize];
            width = width.max(data.size.x + data.margin.left + data.margin.right);
        }
        let first = compact.nodes[layer[0] as usize].clone();
        let last = compact.nodes[*layer.last().unwrap() as usize].clone();
        let top = first.position.y - first.margin.top;
        let bottom = last.position.y + last.size.y + last.margin.bottom;
        let height = bottom - top;
        *graph.layers()[layer_index].lock().size() = KVector::with_values(width, height);
        min_y = min_y.min(top);
        max_y = max_y.max(bottom);
    }
    if compact.layers.iter().all(Vec::is_empty) {
        min_y = 0.0;
        max_y = 0.0;
    }
    graph.size().y = max_y - min_y;
    graph.offset().y -= min_y;

    let node_spacing = graph
        .get_property(LayeredOptions::SPACING_NODE_NODE_BETWEEN_LAYERS)
        .unwrap_or(0.0);
    let edge_spacing = graph
        .get_property(LayeredOptions::SPACING_EDGE_EDGE_BETWEEN_LAYERS)
        .unwrap_or(0.0);
    let edge_space_factor = java_min(1.0, edge_spacing / node_spacing);
    let mut x_offset = 0.0;
    for (layer_index, layer) in compact.layers.clone().iter().enumerate() {
        let layer_width = graph.layers()[layer_index].lock().size_ref().x;
        place_horizontally(compact, layer, layer_width, x_offset);
        let mut max_difference = 0.0f64;
        for &node in layer {
            let mut node_difference = 0.0f64;
            for &port in compact.ports_of(node as usize) {
                for &edge_index in compact.outgoing(port) {
                    let target = compact.edges[edge_index as usize].target;
                    node_difference = node_difference.max(
                        (absolute_port_y(compact, target) - absolute_port_y(compact, port)).abs(),
                    );
                }
            }
            max_difference = max_difference.max(node_difference);
        }
        let mut spacing = 0.4 * edge_space_factor * max_difference;
        if layer_index + 1 < compact.layers.len() {
            spacing += node_spacing;
        }
        x_offset += layer_width + spacing;
    }
    graph.size().x = x_offset;
}

fn place_horizontally(compact: &mut CompactGraph, layer: &[u32], width: f64, offset: f64) {
    let max_left = layer
        .iter()
        .map(|&node| compact.nodes[node as usize].margin.left)
        .fold(0.0f64, f64::max);
    let max_right = layer
        .iter()
        .map(|&node| compact.nodes[node as usize].margin.right)
        .fold(0.0f64, f64::max);

    for &node in layer {
        let alignment = compact.nodes[node as usize].alignment;
        let ratio = match alignment {
            Alignment::Left => 0.0,
            Alignment::Right => 1.0,
            Alignment::Center => 0.5,
            _ => {
                let mut inputs = 0;
                let mut outputs = 0;
                for &port in compact.ports_of(node as usize) {
                    if !compact.incoming(port).is_empty() {
                        inputs += 1;
                    }
                    if !compact.outgoing(port).is_empty() {
                        outputs += 1;
                    }
                }
                if inputs + outputs == 0 {
                    0.5
                } else {
                    outputs as f64 / (inputs + outputs) as f64
                }
            }
        };
        let data = &mut compact.nodes[node as usize];
        let mut x = (width - data.size.x) * ratio;
        if ratio > 0.5 {
            x -= max_right * 2.0 * (ratio - 0.5);
        } else if ratio < 0.5 {
            x += max_left * 2.0 * (0.5 - ratio);
        }
        if x < data.margin.left {
            x = data.margin.left;
        }
        let maximum = width - data.margin.right - data.size.x;
        if x > maximum {
            x = maximum;
        }
        data.position.x = offset + x;
    }
}
