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
        for side in [PortSide::East, PortSide::West] {
            let mut ports: Vec<u32> = compact
                .ports_of(node)
                .iter()
                .filter(|&port| compact.port_side_of(port as usize) == side)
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
            let node_width = compact.nodes[node].size.x;
            for port in ports {
                let data = compact.port_position_mut(port as usize);
                data.x = if side == PortSide::East {
                    node_width
                } else {
                    0.0
                };
                data.y = current;
                current += between;
            }
        }
    }
}

fn segment_id(compact: &CompactGraph, ids: &[i32], node: impl Index) -> i32 {
    let node = node.index();
    if (node) < compact.nodes.len() {
        ids[node]
    } else {
        compact.aux_nodes[node - compact.nodes.len()].scratch
    }
}

fn set_segment_id(compact: &mut CompactGraph, ids: &mut [i32], node: impl Index, value: i32) {
    let node = node.index();
    if (node) < compact.nodes.len() {
        ids[node] = value;
    } else {
        compact.aux_nodes[node - compact.nodes.len()].scratch = value;
    }
}

fn priority(compact: &CompactGraph, priorities: &[i32], node: impl Index) -> i32 {
    let node = node.index();
    if (node) < compact.nodes.len() {
        priorities[node]
    } else {
        compact.chains[compact.chain_of(node - compact.nodes.len()) as usize].priority
    }
}

fn count(compact: &CompactGraph, counts: &[u32], node: impl Index) -> u32 {
    let node = node.index();
    if (node) < compact.nodes.len() {
        counts[node]
    } else {
        compact.aux_deflection[node - compact.nodes.len()]
    }
}

fn increment_count(compact: &mut CompactGraph, counts: &mut [u32], node: impl Index) {
    let node = node.index();
    let node = node.index();
    if (node) < compact.nodes.len() {
        counts[node] += 1;
    } else {
        compact.aux_deflection[node - compact.nodes.len()] += 1;
    }
}

fn index_in_layer(compact: &CompactGraph, indices: &[usize], node: impl Index) -> usize {
    let node = node.index();
    if (node) < compact.nodes.len() {
        indices[node]
    } else {
        compact.aux_nodes[node - compact.nodes.len()].scratch as usize
    }
}

fn set_index_in_layer(
    compact: &mut CompactGraph,
    indices: &mut [usize],
    node: impl Index,
    value: usize,
) {
    let node = node.index();
    if (node) < compact.nodes.len() {
        indices[node] = value;
    } else {
        compact.aux_nodes[node - compact.nodes.len()].scratch = value as i32;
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
    compact.prepare_aux_positions();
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

fn sort_segments(compact: &mut CompactGraph) -> (Vec<LinearSegment>, Vec<i32>, Vec<i32>, Vec<i32>) {
    let mut segment_ids = vec![-1i32; compact.nodes.len()];
    for aux in &mut compact.aux_nodes {
        aux.scratch = -1;
    }
    let mut input_priorities = vec![i32::MIN; compact.nodes.len()];
    let mut output_priorities = vec![i32::MIN; compact.nodes.len()];
    for node in 0..compact.nodes.len() {
        for port in compact.ports_of(node) {
            for edge in compact.incoming(port) {
                input_priorities[node] =
                    input_priorities[node].max(compact.edge(edge as usize).priority);
            }
            for edge in compact.outgoing(port) {
                output_priorities[node] =
                    output_priorities[node].max(compact.edge(edge as usize).priority);
            }
        }
    }

    let mut segments = Vec::new();
    for layer_index in 0..compact.layers.len() {
        for node_index in 0..compact.layers[layer_index].len() {
            let node = compact.layers[layer_index][node_index];
            if segment_id(compact, &segment_ids, node) < 0 {
                let mut segment = LinearSegment::new(segments.len());
                fill_segment(compact, node, &mut segment, &mut segment_ids);
                segments.push(segment);
            }
        }
    }

    let mut outgoing: Vec<Vec<u32>> = vec![Vec::new(); segments.len()];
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
            let target = target as usize;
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
            set_segment_id(compact, &mut segment_ids, node, rank as i32);
        }
        ranked[rank] = segment;
    }

    (ranked, segment_ids, input_priorities, output_priorities)
}

fn fill_segment(
    compact: &mut CompactGraph,
    root: u32,
    segment: &mut LinearSegment,
    segment_ids: &mut [i32],
) {
    let mut pending = Some(root);
    'node_walk: while let Some(node) = pending.take() {
        if segment_id(compact, segment_ids, node) >= 0 {
            continue;
        }
        set_segment_id(compact, segment_ids, node, segment.id as i32);
        segment.nodes.push(node);
        let node_type = compact.node_type_of(node);
        segment.node_type = node_type;
        if matches!(node_type, NodeType::LongEdge | NodeType::NorthSouthPort) {
            for port in compact.ports_of(node) {
                for edge in compact.outgoing(port) {
                    let target_port = compact.edge(edge as usize).target;
                    let target = compact.port_owner_of(target_port as usize);
                    let target_type = compact.node_type_of(target as usize);
                    if compact.layer_of(node) != compact.layer_of(target as usize)
                        && matches!(target_type, NodeType::LongEdge | NodeType::NorthSouthPort)
                        && segment_id(compact, segment_ids, target as usize) < 0
                    {
                        pending = Some(target);
                        continue 'node_walk;
                    }
                }
            }
        }
    }
}

fn create_segment_dependencies(
    compact: &mut CompactGraph,
    segments: &mut Vec<LinearSegment>,
    segment_ids: &mut [i32],
    outgoing: &mut Vec<Vec<u32>>,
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
            let segment_id =
                segment_id(compact, segment_ids, layer[index] as usize).max(0) as usize;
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
            let mut current = segment_id(compact, segment_ids, node).max(0) as usize;
            if split_at[index] {
                if let Some(previous) = previous_node {
                    let previous_id =
                        segment_id(compact, segment_ids, previous as usize).max(0) as usize;
                    incoming_count[current] -= 1;
                    if let Some(position) = outgoing[previous_id]
                        .iter()
                        .position(|&candidate| candidate == current as u32)
                    {
                        outgoing[previous_id].remove(position);
                    }
                }
                let new_segment = segments[current].split(node, next_id, segment_ids);
                segments.push(new_segment);
                outgoing.push(Vec::new());
                incoming_count.push(if previous_node.is_some() { 1 } else { 0 });
                if let Some(previous) = previous_node {
                    let previous_id =
                        segment_id(compact, segment_ids, previous as usize).max(0) as usize;
                    outgoing[previous_id].push(next_id as u32);
                }
                current = next_id;
                next_id += 1;
            }
            if index + 1 < layer.len() {
                let next =
                    segment_id(compact, segment_ids, layer[index + 1] as usize).max(0) as usize;
                outgoing[current].push(next as u32);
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
            let layer = compact.layer_of(node) as usize;
            let spacing = match recent[layer] {
                Some(previous) => spacings.get_vertical_spacing_for_types(
                    compact.node_type_of(previous as usize),
                    compact.node_type_of(node),
                ),
                None => initial_spacing,
            };
            uppermost = uppermost.max(layer_sizes[layer] + spacing);
        }
        for &node in &segment.nodes {
            let layer = compact.layer_of(node) as usize;
            let margin_top = compact.margin_top_of(node);
            let height = compact.height_of(node);
            let margin_bottom = compact.margin_bottom_of(node);
            let top = uppermost + margin_top;
            *compact.node_position_y_mut(node) = top;
            layer_sizes[layer] = top + height + margin_bottom;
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
    own_anchor_y: f64,
    other_port_y: f64,
    other_anchor_y: f64,
}

#[inline]
fn reset_neighbor_indices(indices: &mut Vec<u32>, len: usize) {
    assert!(len <= indices.capacity());
    // SAFETY: every slot is initialized by the following loop before any read.
    unsafe { indices.set_len(len) };
    for (index, slot) in indices.iter_mut().enumerate() {
        *slot = index as u32;
    }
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
    let mut active_offsets = Vec::with_capacity(segments.len() + 1);
    let mut active_nodes = Vec::new();
    active_offsets.push(0u32);
    for segment in segments.iter() {
        for &node in &segment.nodes {
            if edge_offsets[node as usize] != edge_offsets[node as usize + 1] {
                active_nodes.push(node);
            }
        }
        active_offsets.push(active_nodes.len() as u32);
    }
    let mut vertical_spacings = [None; NodeType::COUNT * NodeType::COUNT];
    let (base_offsets, chainable) = build_region_neighbors(compact, segment_ids);
    let pair_count = base_offsets.last().copied().unwrap_or(0) as usize;
    let mut neighbor_offsets = base_offsets.clone();
    let mut neighbor_indices = (0..pair_count as u32).collect::<Vec<_>>();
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
        neighbor_offsets.clone_from(&base_offsets);
        reset_neighbor_indices(&mut neighbor_indices, pair_count);
        let incoming = rubber || forward_pendulum;
        let outgoing = rubber || !forward_pendulum;
        let mut total = 0.0;
        let mut parents: Vec<u32> = (0..segments.len() as u32).collect();
        let mut region_sizes = vec![1u32; segments.len()];
        for (segment_index, segment) in segments.iter_mut().enumerate() {
            let active = &active_nodes[active_offsets[segment_index] as usize
                ..active_offsets[segment_index + 1] as usize];
            let (deflection, weight) = compute_deflection(
                compact,
                &edge_offsets,
                &edges,
                active,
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
            segment_ids,
            chainable,
            &base_offsets,
            &mut neighbor_offsets,
            &mut neighbor_indices,
            spacings,
            &mut vertical_spacings,
            collision_threshold,
            &mut parents,
            &mut region_sizes,
        ) {}

        for (index, segment) in segments.iter().enumerate() {
            let region = region_index(&mut parents, index);
            let deflection = segments[region].deflection;
            if deflection != 0.0 {
                for &node in &segment.nodes {
                    *compact.node_position_y_mut(node) += deflection;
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
    compact: &mut CompactGraph,
    segments: &[LinearSegment],
    segment_ids: &[i32],
    mut visit: impl FnMut(&mut CompactGraph, u32, DeflectionEdge),
) {
    for segment in segments {
        for &node in &segment.nodes {
            if compact.is_aux_node(node) {
                let dummy = (node - compact.nodes.len() as u32) as usize;
                let chain = compact.chains[compact.chain_of(dummy) as usize];
                let current_segment = segment_id(compact, segment_ids, node);
                for (other_port, outgoing) in [
                    (compact.dummy_target(dummy), true),
                    (compact.dummy_source(dummy), false),
                ] {
                    let other_node = compact.port_owner_of(other_port as usize);
                    if segment_id(compact, segment_ids, other_node) == current_segment {
                        continue;
                    }
                    let (other_port_y, other_anchor_y) = port_y_parts(compact, other_port);
                    visit(
                        compact,
                        node,
                        DeflectionEdge {
                            other_node,
                            priority: chain.priority,
                            outgoing,
                            own_port_y: 0.0,
                            own_anchor_y: 0.0,
                            other_port_y,
                            other_anchor_y,
                        },
                    );
                }
                continue;
            }
            for port_index in 0..compact.ports_of(node).len() {
                let port = compact.ports_of(node).get(port_index).unwrap();
                let (own_port_y, own_anchor_y) = port_y_parts(compact, port);
                for outgoing in [true, false] {
                    let edge_count = if outgoing {
                        compact.outgoing(port).len()
                    } else {
                        compact.incoming(port).len()
                    };
                    for edge_index in 0..edge_count {
                        let edge_index = if outgoing {
                            compact.outgoing(port).get(edge_index).unwrap()
                        } else {
                            compact.incoming(port).get(edge_index).unwrap()
                        };
                        let edge = compact.edge(edge_index as usize);
                        let outgoing = compact.outgoing(port).contains(&edge_index);
                        let other_port = if outgoing { edge.target } else { edge.source };
                        let other_node = compact.port_owner_of(other_port as usize);
                        if segment_id(compact, segment_ids, other_node)
                            == segment_id(compact, segment_ids, node)
                        {
                            continue;
                        }
                        let (other_port_y, other_anchor_y) = port_y_parts(compact, other_port);

                        visit(
                            compact,
                            node,
                            DeflectionEdge {
                                other_node,
                                priority: edge.priority,
                                outgoing,
                                own_port_y,
                                own_anchor_y,
                                other_port_y,
                                other_anchor_y,
                            },
                        );
                    }
                }
            }
        }
    }
}

fn build_deflection_edges(
    compact: &mut CompactGraph,
    segments: &[LinearSegment],
    segment_ids: &[i32],
) -> (Vec<u32>, Vec<DeflectionEdge>) {
    let mut counts = vec![0u32; compact.nodes.len()];
    for value in &mut compact.aux_deflection {
        *value = 0;
    }
    visit_deflection_edges(compact, segments, segment_ids, |compact, node, _edge| {
        increment_count(compact, &mut counts, node);
    });
    let mut offsets = Vec::with_capacity(compact.node_count() + 1);
    offsets.push(0u32);
    for node in 0..compact.node_count() {
        offsets.push(offsets.last().unwrap() + count(compact, &counts, node));
    }
    let mut edges = vec![
        DeflectionEdge {
            other_node: 0,
            priority: 0,
            outgoing: false,
            own_port_y: 0.0,
            own_anchor_y: 0.0,
            other_port_y: 0.0,
            other_anchor_y: 0.0,
        };
        offsets.last().copied().unwrap() as usize
    ];
    let mut cursors = offsets[..offsets.len() - 1].to_vec();
    visit_deflection_edges(compact, segments, segment_ids, |_compact, node, edge| {
        let cursor = &mut cursors[node as usize];
        edges[*cursor as usize] = edge;
        *cursor += 1;
    });
    (offsets, edges)
}

fn build_region_neighbors(compact: &CompactGraph, segment_ids: &[i32]) -> (Vec<u32>, bool) {
    let mut pair_count = 0u32;
    let mut offsets = Vec::with_capacity(compact.layers.len() + 1);
    let mut chainable = true;
    for layer in &compact.layers {
        offsets.push(pair_count);
        let mut previous_segment2 = None;
        for pair in layer.windows(2) {
            let segment1 = segment_id(compact, segment_ids, pair[0]).max(0) as u32;
            let segment2 = segment_id(compact, segment_ids, pair[1]).max(0) as u32;
            pair_count += 1;
            if segment1 == segment2 {
                chainable = false;
            } else {
                if previous_segment2.is_some_and(|previous| previous != segment1) {
                    chainable = false;
                }
                previous_segment2 = Some(segment2);
            }
        }
    }
    offsets.push(pair_count);
    (offsets, chainable)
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
        if offsets[node as usize] == offsets[node as usize + 1] {
            continue;
        }
        let input = if incoming {
            priority(compact, input_priorities, node)
        } else {
            i32::MIN
        };
        let output = if outgoing {
            priority(compact, output_priorities, node)
        } else {
            i32::MIN
        };
        let minimum = input.max(output);
        let own_y = compact.position_y_of(node);
        let mut node_deflection = 0.0;
        let mut edge_weight_sum = 0;
        for edge in &edges[offsets[node as usize] as usize..offsets[node as usize + 1] as usize] {
            if (edge.outgoing && !outgoing) || (!edge.outgoing && !incoming) {
                continue;
            }
            let other = edge.other_node;
            let other_priority = priority(compact, input_priorities, other).max(priority(
                compact,
                output_priorities,
                other,
            ));
            if edge.priority >= minimum && edge.priority >= other_priority {
                let other_position =
                    (compact.position_y_of(other) + edge.other_port_y) + edge.other_anchor_y;
                let port_position = (own_y + edge.own_port_y) + edge.own_anchor_y;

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

#[allow(clippy::too_many_arguments)]
fn merge_regions(
    compact: &CompactGraph,
    segments: &mut [LinearSegment],
    segment_ids: &[i32],
    chainable: bool,
    base_offsets: &[u32],
    active_offsets: &mut Vec<u32>,
    active_indices: &mut Vec<u32>,
    spacings: &crate::org::eclipse::elk::alg::layered::options::Spacings,
    vertical_spacings: &mut [Option<f64>],
    threshold: f64,
    parents: &mut [u32],
    region_sizes: &mut [u32],
) -> bool {
    let old_offsets = active_offsets.clone();
    active_offsets.clear();
    let mut write = 0;
    let mut changed = false;
    for layer in 0..old_offsets.len() - 1 {
        active_offsets.push(write as u32);
        let start = old_offsets[layer] as usize;
        let end = old_offsets[layer + 1] as usize;
        if start == end {
            continue;
        }
        let first_pair_index = active_indices[start] as usize - base_offsets[layer] as usize;
        let first_node = compact.layers[layer][first_pair_index];
        let first_segment1 = segment_id(compact, segment_ids, first_node).max(0) as usize;
        let mut region1 = region_index(parents, first_segment1);
        for read in start..end {
            let pair_index = active_indices[read] as usize - base_offsets[layer] as usize;
            let node1 = compact.layers[layer][pair_index] as usize;
            let node2 = compact.layers[layer][pair_index + 1] as usize;
            let segment1 = segment_id(compact, segment_ids, node1).max(0) as usize;
            let segment2 = segment_id(compact, segment_ids, node2).max(0) as usize;
            let (current_region1, mut region2) = if chainable {
                (
                    region_index(parents, segment1),
                    region_index(parents, segment2),
                )
            } else {
                (region1, region_index(parents, segment2))
            };
            let mut retain = true;
            if current_region1 == region2 {
                retain = !chainable;
            } else {
                let node1_position = compact.position_y_of(node1);
                let node1_size = compact.height_of(node1);
                let node1_margin_bottom = compact.margin_bottom_of(node1);
                let node2_position = compact.position_y_of(node2);
                let node2_margin_top = compact.margin_top_of(node2);
                let node1_type = compact.node_type_of(node1);
                let node2_type = compact.node_type_of(node2);
                let spacing_index = node1_type.ordinal() * NodeType::COUNT + node2_type.ordinal();
                let spacing = match vertical_spacings[spacing_index] {
                    Some(spacing) => spacing,
                    None => {
                        let spacing =
                            spacings.get_vertical_spacing_for_types(node1_type, node2_type);
                        vertical_spacings[spacing_index] = Some(spacing);
                        spacing
                    }
                };
                let node1_extent = node1_position
                    + node1_size
                    + node1_margin_bottom
                    + segments[current_region1].deflection
                    + spacing;
                let node2_extent = node2_position - node2_margin_top + segments[region2].deflection;
                if node1_extent > node2_extent + threshold {
                    let weight_sum = segments[current_region1].weight + segments[region2].weight;
                    if weight_sum > 0 {
                        let new_deflection = (segments[region2].weight as f64
                            * segments[region2].deflection
                            + segments[current_region1].weight as f64
                                * segments[current_region1].deflection)
                            / weight_sum as f64;
                        let (new_root, old_root) =
                            if region_sizes[current_region1] < region_sizes[region2] {
                                (region2, current_region1)
                            } else {
                                (current_region1, region2)
                            };
                        segments[new_root].deflection = new_deflection;
                        segments[new_root].weight = weight_sum;
                        region_sizes[new_root] += region_sizes[old_root];
                        parents[old_root] = new_root as u32;
                        region2 = new_root;
                        changed = true;
                        retain = !chainable;
                    }
                }
            }
            if retain {
                active_indices[write] = active_indices[read];
                write += 1;
            }
            region1 = region2;
        }
    }
    active_offsets.push(write as u32);
    active_indices.truncate(write);
    changed
}

fn post_process(
    compact: &mut CompactGraph,
    segments: &[LinearSegment],
    spacings: &crate::org::eclipse::elk::alg::layered::options::Spacings,
) {
    let mut layer_indices = vec![0usize; compact.nodes.len()];
    for layer_index in 0..compact.layers.len() {
        for index in 0..compact.layers[layer_index].len() {
            let node = compact.layers[layer_index][index];
            set_index_in_layer(compact, &mut layer_indices, node, index);
        }
    }
    for segment in segments {
        let mut min_above = f64::from(i32::MAX);
        let mut min_below = f64::from(i32::MAX);
        for &node in &segment.nodes {
            let layer = compact.layer_of(node) as usize;
            let index = index_in_layer(compact, &layer_indices, node);
            let layer_nodes = &compact.layers[layer];
            let node_position = compact.position_y_of(node);
            let node_size = compact.height_of(node);
            let node_margin_top = compact.margin_top_of(node);
            let node_margin_bottom = compact.margin_bottom_of(node);
            let node_type = compact.node_type_of(node);
            let above = if index > 0 {
                let neighbor = layer_nodes[index - 1];
                let spacing = spacings.get_vertical_spacing_for_types(
                    node_type,
                    compact.node_type_of(neighbor as usize),
                );
                let neighbor_position = compact.position_y_of(neighbor);
                let neighbor_size = compact.height_of(neighbor);
                let neighbor_margin_bottom = compact.margin_bottom_of(neighbor);
                node_position
                    - node_margin_top
                    - (neighbor_position + neighbor_size + neighbor_margin_bottom + spacing)
            } else {
                node_position - node_margin_top
            };
            min_above = min_above.min(above);
            let below = if index + 1 < layer_nodes.len() {
                let neighbor = layer_nodes[index + 1];
                let spacing = spacings.get_vertical_spacing_for_types(
                    node_type,
                    compact.node_type_of(neighbor as usize),
                );
                let neighbor_position = compact.position_y_of(neighbor);
                let neighbor_margin_top = compact.margin_top_of(neighbor);
                neighbor_position
                    - neighbor_margin_top
                    - (node_position + node_size + node_margin_bottom + spacing)
            } else {
                2.0 * node_position
            };
            min_below = min_below.min(below);
        }

        let mut displacement = f64::from(i32::MAX);
        let mut found = false;
        if let Some(&first) = segment.nodes.first() {
            for port in compact.ports_of(first as usize) {
                let position = absolute_port_y(compact, port);
                for edge in compact.incoming(port) {
                    let source = compact.edge(edge as usize).source;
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
            for port in compact.ports_of(last as usize) {
                let position = absolute_port_y(compact, port);
                for edge in compact.outgoing(port) {
                    let target = compact.edge(edge as usize).target;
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
                *compact.node_position_y_mut(node) += displacement;
            }
        }
    }
}

fn port_y_parts(compact: &CompactGraph, port: u32) -> (f64, f64) {
    if let Some(slot) = compact.original_port_slot(port as usize) {
        let port = &compact.ports[slot];
        (port.position.y, port.anchor.y)
    } else {
        (0.0, 0.0)
    }
}

fn absolute_port_y(compact: &CompactGraph, port: u32) -> f64 {
    let node = compact.port_owner_of(port as usize);
    let (port_y, anchor_y) = port_y_parts(compact, port);
    (compact.position_y_of(node) + port_y) + anchor_y
}

#[inline]
fn region_index(parents: &mut [u32], mut index: usize) -> usize {
    while parents[index] as usize != index {
        let parent = parents[index] as usize;
        let grandparent = parents[parent];
        parents[index] = grandparent;
        index = grandparent as usize;
    }
    index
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
            let data = &compact.node(node);
            width = width.max(data.size.x + data.margin.left + data.margin.right);
        }
        let first = compact.node(layer[0] as usize).clone();
        let last = compact.node(*layer.last().unwrap() as usize).clone();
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
    for layer_index in 0..compact.layers.len() {
        let layer = std::mem::take(&mut compact.layers[layer_index]);
        let layer_width = graph.layers()[layer_index].lock().size_ref().x;
        place_horizontally(compact, &layer, layer_width, x_offset);
        let mut max_difference = 0.0f64;
        for &node in &layer {
            if compact.is_aux_node(node) {
                let target = compact.dummy_target((node - compact.nodes.len() as u32) as usize);
                let difference =
                    (absolute_port_y(compact, target) - compact.position_y_of(node)).abs();
                max_difference = max_difference.max(difference);
                continue;
            }
            let mut node_difference = 0.0f64;
            for port in compact.ports_of(node) {
                for edge_index in compact.outgoing(port) {
                    let target = compact.edge(edge_index as usize).target;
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
        compact.layers[layer_index] = layer;
    }
    graph.size().x = x_offset;
}

fn place_horizontally(compact: &mut CompactGraph, layer: &[u32], width: f64, offset: f64) {
    let max_left = layer
        .iter()
        .map(|&node| compact.margin_of(node).left)
        .fold(0.0f64, f64::max);
    let max_right = layer
        .iter()
        .map(|&node| compact.margin_of(node).right)
        .fold(0.0f64, f64::max);

    for &node in layer {
        if compact.is_aux_node(node) {
            compact.set_node_x(node, offset + (width - 0.0) * 0.5);
            continue;
        }
        let alignment = compact.alignment_of(node);
        let ratio = match alignment {
            Alignment::Left => 0.0,
            Alignment::Right => 1.0,
            Alignment::Center => 0.5,
            _ => {
                let mut inputs = 0;
                let mut outputs = 0;
                for port in compact.ports_of(node) {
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
        let size = compact.size_of(node);
        let margin = compact.margin_of(node);
        let mut x = (width - size.x) * ratio;
        if ratio > 0.5 {
            x -= max_right * 2.0 * (ratio - 0.5);
        } else if ratio < 0.5 {
            x += max_left * 2.0 * (0.5 - ratio);
        }
        if x < margin.left {
            x = margin.left;
        }
        let maximum = width - margin.right - size.x;
        if x > maximum {
            x = maximum;
        }
        compact.set_node_x(node, offset + x);
    }
}
