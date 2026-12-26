use org_eclipse_elk_core::org::eclipse::elk::core::options::port_side::PortSide;
use org_eclipse_elk_core::org::eclipse::elk::core::util::java_tim_sort::java_tim_sort;

use super::*;

const RANDOM_AMOUNT: f32 = 0.07_f32;

#[derive(Clone, Copy, Default)]
struct BarycenterState {
    barycenter: Option<f64>,
}

#[derive(Clone)]
struct OrderSnapshot {
    layers: Vec<Vec<u32>>,
    ports: Vec<u32>,
}

#[derive(Clone)]
struct HyperedgeCache {
    left_offsets: Vec<u32>,
    left_ports: Vec<u32>,
    right_offsets: Vec<u32>,
    right_ports: Vec<u32>,
}

#[derive(Clone, Copy)]
struct Corner {
    primary: i32,
    secondary: i32,
    hyperedge: usize,
    close: bool,
}

#[derive(Default)]
struct RadixScratch {
    keys: Vec<u64>,
    key_buffer: Vec<u64>,
    nodes: Vec<u32>,
    node_buffer: Vec<u32>,
    none_nodes: Vec<u32>,
    chain_nodes: Vec<u32>,
    free_nodes: Vec<u32>,
    merged_nodes: Vec<u32>,
}

struct State {
    port_ranks: Vec<f64>,
    port_barycenter: Vec<f64>,
    barycenters: Vec<BarycenterState>,
    aux_barycenters: Vec<f64>,
    bary_layer: usize,
    rank_layers: [usize; 2],
    rank_maps: [FxHashMap<u32, f32>; 2],
    next_rank_map: usize,
    node_relative: bool,
    currently_best: Option<OrderSnapshot>,
    hyperedge_layers: Vec<bool>,
    caches: Vec<Option<HyperedgeCache>>,
    positions: Vec<i32>,
    node_order: Vec<i32>,
    covered_nodes: Vec<bool>,
    tree: Vec<i32>,
    inversion_values: Vec<i32>,
    inversion_scratch: Vec<i32>,
    he_keys: Vec<(i32, i32)>,
    left_corners: Vec<Corner>,
    right_corners: Vec<Corner>,
    radix: RadixScratch,
}

fn barycenter_from_parts(
    original: &[BarycenterState],
    aux: &[AuxNode],
    aux_barycenters: &[f64],
    original_count: usize,
    node: impl Index,
) -> Option<f64> {
    let node = node.index();
    if (node) < original_count {
        original[node].barycenter
    } else {
        let slot = aux[node - original_count].scratch as usize;
        let value = aux_barycenters[slot];
        (!value.is_nan()).then_some(value)
    }
}

fn barycenter(compact: &CompactGraph, state: &State, node: impl Index) -> Option<f64> {
    let node = node.index();
    if node < compact.nodes.len() {
        state.barycenters[node].barycenter
    } else {
        debug_assert_eq!(state.bary_layer, compact.layer_of(node) as usize);
        let slot = compact.aux_nodes[node - compact.nodes.len()].scratch as usize;
        let value = state.aux_barycenters[slot];
        (!value.is_nan()).then_some(value)
    }
}

fn set_barycenter(
    compact: &mut CompactGraph,
    state: &mut State,
    node: impl Index,
    value: Option<f64>,
) {
    let node = node.index();
    if node < compact.nodes.len() {
        state.barycenters[node].barycenter = value;
    } else {
        debug_assert_eq!(state.bary_layer, compact.layer_of(node) as usize);
        let slot = compact.aux_nodes[node - compact.nodes.len()].scratch as usize;
        state.aux_barycenters[slot] = value.unwrap_or(f64::NAN);
    }
}

fn prepare_barycenter_layer(compact: &mut CompactGraph, state: &mut State, layer: usize) {
    state.bary_layer = layer;
    state.aux_barycenters.clear();
    state
        .aux_barycenters
        .resize(compact.layers[layer].len(), f64::NAN);
    for (slot, &node) in compact.layers[layer].iter().enumerate() {
        if compact.is_aux_node(node) {
            compact.aux_nodes[(node - compact.nodes.len() as u32) as usize].scratch = slot as i32;
        }
    }
}

fn float_radix_key(value: f64) -> u64 {
    // IEEE-754 bits are orderable after flipping the sign handling. Both zero
    // representations compare equal in ELK and therefore must share a key.
    let bits = value.to_bits();
    let bits = if bits == 0x8000_0000_0000_0000 {
        0
    } else {
        bits
    };
    let sign = 0x8000_0000_0000_0000;
    if bits & sign == 0 {
        bits ^ sign
    } else {
        !bits
    }
}

fn radix_pass(
    source_nodes: &[u32],
    source_keys: &[u64],
    target_nodes: &mut [u32],
    target_keys: &mut [u64],
    shift: u32,
) {
    let mut counts = [0usize; 256];
    for &key in source_keys {
        counts[((key >> shift) & 0xff) as usize] += 1;
    }
    let mut offset = 0;
    for count in &mut counts {
        let bucket_size = *count;
        *count = offset;
        offset += bucket_size;
    }
    for index in 0..source_nodes.len() {
        let key = source_keys[index];
        let bucket = ((key >> shift) & 0xff) as usize;
        let target = counts[bucket];
        target_nodes[target] = source_nodes[index];
        target_keys[target] = key;
        counts[bucket] = target + 1;
    }
}

fn sort_layer_by_barycenter(
    layer: &mut [u32],
    original: &[BarycenterState],
    aux: &[AuxNode],
    aux_barycenters: &[f64],
    original_count: usize,
    scratch: &mut RadixScratch,
) {
    let mut use_radix = layer.len() >= 32;
    let mut ordered = true;
    let mut minimum_key = u64::MAX;
    let mut maximum_key = 0u64;
    if use_radix {
        scratch.nodes.clear();
        scratch.nodes.reserve(layer.len());
        scratch.none_nodes.clear();
        scratch.keys.clear();
        scratch.keys.reserve(layer.len());
        let mut previous_key = 0u64;
        for &node in layer.iter() {
            match barycenter_from_parts(original, aux, aux_barycenters, original_count, node) {
                Some(value) if value.is_nan() => {
                    use_radix = false;
                    break;
                }
                Some(value) => {
                    let key = float_radix_key(value);
                    if !scratch.keys.is_empty() && key < previous_key {
                        ordered = false;
                    }
                    previous_key = key;
                    minimum_key = minimum_key.min(key);
                    maximum_key = maximum_key.max(key);
                    scratch.nodes.push(node);
                    scratch.keys.push(key);
                }
                None => scratch.none_nodes.push(node),
            }
        }
    }
    if use_radix {
        let key_range = minimum_key ^ maximum_key;
        let passes = if scratch.nodes.is_empty() || key_range == 0 {
            0
        } else {
            (u64::BITS - key_range.leading_zeros()).div_ceil(8) as usize
        };
        if !ordered && passes > 0 {
            scratch.node_buffer.resize(scratch.nodes.len(), 0);
            scratch.key_buffer.resize(scratch.nodes.len(), 0);
            for pass in 0..passes {
                let shift = (pass * 8) as u32;
                if pass % 2 == 0 {
                    radix_pass(
                        &scratch.nodes,
                        &scratch.keys,
                        &mut scratch.node_buffer,
                        &mut scratch.key_buffer,
                        shift,
                    );
                } else {
                    radix_pass(
                        &scratch.node_buffer,
                        &scratch.key_buffer,
                        &mut scratch.nodes,
                        &mut scratch.keys,
                        shift,
                    );
                }
            }
        }
        let sorted = if ordered || passes % 2 == 0 {
            &scratch.nodes
        } else {
            &scratch.node_buffer
        };
        layer[..sorted.len()].copy_from_slice(sorted);
        layer[sorted.len()..].copy_from_slice(&scratch.none_nodes);
        return;
    }
    java_tim_sort(layer, |&first, &second| {
        let first_bary =
            barycenter_from_parts(original, aux, aux_barycenters, original_count, first);
        let second_bary =
            barycenter_from_parts(original, aux, aux_barycenters, original_count, second);
        compare_optional_barycenters(first_bary, second_bary) as i32
    });
}

fn port_rank(compact: &CompactGraph, state: &State, port: impl Index) -> f64 {
    let port = port.index();
    if let Some(slot) = compact.original_port_slot(port as u32) {
        state.port_ranks[slot]
    } else {
        let dummy = (port - compact.dummy_port_base) / 2;
        let layer = compact.layer_of(compact.port_owner_of(port as u32)) as usize;
        state
            .rank_layers
            .iter()
            .position(|&candidate| candidate == layer)
            .and_then(|slot| state.rank_maps[slot].get(&(dummy as u32)).copied())
            .unwrap_or(0.0) as f64
    }
}

fn set_port_rank(compact: &mut CompactGraph, state: &mut State, port: impl Index, value: f64) {
    let port = port.index();
    if let Some(slot) = compact.original_port_slot(port as u32) {
        state.port_ranks[slot] = value;
    } else {
        let dummy = (port - compact.dummy_port_base) / 2;
        let layer = compact.layer_of(compact.port_owner_of(port as u32)) as usize;
        let slot = state
            .rank_layers
            .iter()
            .position(|&candidate| candidate == layer)
            .unwrap_or_else(|| prepare_rank_layer(compact, state, layer));
        state.rank_maps[slot].insert(dummy as u32, value as f32);
    }
}

fn target_position(compact: &CompactGraph, state: &State, port: impl Index) -> i32 {
    let port = port.index();
    if let Some(slot) = compact.original_port_slot(port as u32) {
        state.positions[slot]
    } else {
        compact.aux_nodes[(port - compact.dummy_port_base) / 2].scratch
    }
}

fn set_target_position(
    compact: &mut CompactGraph,
    state: &mut State,
    port: impl Index,
    value: i32,
) {
    let port = port.index();
    if let Some(slot) = compact.original_port_slot(port as u32) {
        state.positions[slot] = value;
    } else {
        compact.aux_nodes[(port - compact.dummy_port_base) / 2].scratch = value;
    }
}

fn prepare_rank_layer(_compact: &mut CompactGraph, state: &mut State, layer: usize) -> usize {
    let slot = state
        .rank_layers
        .iter()
        .position(|&candidate| candidate == layer)
        .unwrap_or(state.next_rank_map);
    state.next_rank_map = (slot + 1) % 2;
    state.rank_layers[slot] = layer;
    state.rank_maps[slot].clear();
    slot
}

pub(super) fn minimize(compact: &mut CompactGraph) {
    let random_seed = compact.random.next_long() as u64;
    let node_relative = compact.random.next_boolean();
    let hyperedge_layers = (0..compact.layers.len().saturating_sub(1))
        .map(|layer| has_hyperedges(compact, layer))
        .collect::<Vec<_>>();
    let cache_len = hyperedge_layers.len();
    let mut state = State {
        port_ranks: vec![0.0; compact.ports.len()],
        port_barycenter: vec![0.0; compact.ports.len()],
        barycenters: vec![BarycenterState::default(); compact.nodes.len()],
        aux_barycenters: Vec::new(),
        bary_layer: usize::MAX,
        rank_layers: [usize::MAX; 2],
        rank_maps: std::array::from_fn(|_| FxHashMap::default()),
        next_rank_map: 0,
        node_relative,
        currently_best: None,
        hyperedge_layers,
        caches: (0..cache_len).map(|_| None).collect(),
        positions: vec![0; compact.ports.len()],
        node_order: vec![0; compact.nodes.len()],
        covered_nodes: vec![false; compact.aux_nodes.len()],
        tree: Vec::new(),
        inversion_values: Vec::new(),
        inversion_scratch: Vec::new(),
        he_keys: Vec::new(),
        left_corners: Vec::new(),
        right_corners: Vec::new(),
        radix: RadixScratch::default(),
    };
    compact.random.set_seed(random_seed);
    let mut best_crossings = i32::MAX;
    let mut best_order = None;
    for _ in 0..compact.thoroughness {
        let forward = compact.random.next_boolean();
        let crossings =
            compact.minimize_with_counter(&mut state, forward, best_crossings, &mut best_order);
        if crossings < best_crossings {
            best_crossings = crossings;
            best_order = state.currently_best.take();
            if best_crossings == 0 {
                break;
            }
        }
    }
    if let Some(best) = best_order {
        compact.layers = best.layers;
        compact.node_port_ids = best.ports;
    }
}

impl CompactGraph {
    fn minimize_with_counter(
        &mut self,
        state: &mut State,
        mut forward: bool,
        global_best: i32,
        best_order: &mut Option<OrderSnapshot>,
    ) -> i32 {
        state.currently_best = None;
        self.randomize_first_layer(state, forward);
        self.sweep(state, forward, true);
        let mut crossings = self.count_crossings(state);
        loop {
            if crossings == 0 {
                return 0;
            }
            if crossings < global_best {
                if state.currently_best.is_none() {
                    // Once a run is below the global best, its strictly
                    // decreasing sweep sequence is guaranteed to improve it.
                    // Reuse the old best allocation instead of cloning anew.
                    state.currently_best = best_order.take();
                }
                if let Some(snapshot) = &mut state.currently_best {
                    for (target, source) in snapshot.layers.iter_mut().zip(&self.layers) {
                        target.clone_from(source);
                    }
                    snapshot.ports.clone_from(&self.node_port_ids);
                } else {
                    state.currently_best = Some(OrderSnapshot {
                        layers: self.layers.clone(),
                        ports: self.node_port_ids.clone(),
                    });
                }
            }
            forward = !forward;
            let old_crossings = crossings;
            self.sweep(state, forward, false);
            crossings = self.count_crossings(state);
            if old_crossings <= crossings {
                return old_crossings;
            }
        }
    }

    fn randomize_first_layer(&mut self, state: &mut State, forward: bool) {
        let layer = if forward { 0 } else { self.layers.len() - 1 };
        prepare_barycenter_layer(self, state, layer);
        for node_index in 0..self.layers[layer].len() {
            let node = self.layers[layer][node_index];
            let value = self.random.next_double();
            set_barycenter(self, state, node, Some(value));
        }
        sort_layer_by_barycenter(
            &mut self.layers[layer],
            &state.barycenters,
            &self.aux_nodes,
            &state.aux_barycenters,
            self.nodes.len(),
            &mut state.radix,
        );
    }

    fn sweep(&mut self, state: &mut State, forward: bool, first_sweep: bool) {
        let start = if forward { 0 } else { self.layers.len() - 1 };
        self.distribute_ports(state, start, forward);
        let mut remaining = self.layers.len() - 1;
        let mut current = if forward { 1 } else { self.layers.len() - 2 };
        while remaining > 0 {
            self.minimize_layer(state, current, forward, !first_sweep);
            self.distribute_ports(state, current, forward);
            remaining -= 1;
            if remaining > 0 {
                current = if forward { current + 1 } else { current - 1 };
            }
        }
    }

    fn minimize_layer(
        &mut self,
        state: &mut State,
        layer: usize,
        forward: bool,
        pre_ordered: bool,
    ) {
        let fixed = if forward { layer - 1 } else { layer + 1 };
        self.calculate_port_ranks(state, fixed, forward);
        prepare_barycenter_layer(self, state, layer);
        self.calculate_barycenters(state, layer, forward);
        fill_unknown_barycenters(self, state, layer, pre_ordered);
        self.sort_layer_by_barycenter_with_chains(state, layer, forward);
    }

    fn node_order(&self, state: &State, node: u32) -> i32 {
        if self.is_aux_node(node) {
            self.aux_nodes[(node - self.nodes.len() as u32) as usize].scratch
        } else {
            state.node_order[node as usize]
        }
    }

    fn compare_for_merge(&self, state: &State, first: u32, second: u32) -> std::cmp::Ordering {
        let ordering = compare_optional_barycenters(
            barycenter(self, state, first),
            barycenter(self, state, second),
        );
        if ordering == std::cmp::Ordering::Equal {
            self.node_order(state, first)
                .cmp(&self.node_order(state, second))
        } else {
            ordering
        }
    }

    fn sort_layer_by_barycenter_with_chains(
        &mut self,
        state: &mut State,
        layer: usize,
        forward: bool,
    ) {
        let original_count = self.nodes.len();
        if self.layers[layer].len() < 32
            || self.layers[layer]
                .iter()
                .any(|&node| barycenter(self, state, node).is_some_and(f64::is_nan))
        {
            sort_layer_by_barycenter(
                &mut self.layers[layer],
                &state.barycenters,
                &self.aux_nodes,
                &state.aux_barycenters,
                original_count,
                &mut state.radix,
            );
            return;
        }
        let fixed = if forward { layer - 1 } else { layer + 1 };
        state.radix.chain_nodes.clear();
        state.radix.free_nodes.clear();
        for &fixed_node in self.layers[fixed].iter() {
            if self.is_aux_node(fixed_node) {
                let dummy = fixed_node - original_count as u32;
                let successor = if forward {
                    self.next_dummy(dummy)
                } else {
                    self.previous_dummy(dummy)
                };
                if successor != u32::MAX {
                    let successor = original_count as u32 + successor;
                    if self.layer_of(successor) == layer as u32 {
                        state.radix.chain_nodes.push(successor);
                    }
                }
            }
        }
        for (index, &node) in self.layers[layer].iter().enumerate() {
            if self.is_aux_node(node) {
                let dummy = (node - original_count as u32) as usize;
                self.aux_nodes[dummy].scratch = index as i32;
                let has_original_predecessor = if forward {
                    self.previous_dummy(dummy) == u32::MAX
                } else {
                    self.next_dummy(dummy) == u32::MAX
                };
                if has_original_predecessor {
                    state.radix.free_nodes.push(node);
                }
            } else {
                state.node_order[node as usize] = index as i32;
                state.radix.free_nodes.push(node);
            }
        }
        let mut covered_valid = true;
        for &node in &state.radix.chain_nodes {
            let dummy = (node - original_count as u32) as usize;
            if state.covered_nodes[dummy] {
                covered_valid = false;
            } else {
                state.covered_nodes[dummy] = true;
            }
        }
        for &node in self.layers[layer].iter() {
            if self.is_aux_node(node) {
                let dummy = (node - original_count as u32) as usize;
                let has_original_predecessor = if forward {
                    self.previous_dummy(dummy) == u32::MAX
                } else {
                    self.next_dummy(dummy) == u32::MAX
                };
                if !has_original_predecessor && !state.covered_nodes[dummy] {
                    covered_valid = false;
                }
            }
        }
        for &node in &state.radix.chain_nodes {
            state.covered_nodes[(node - original_count as u32) as usize] = false;
        }
        let valid = covered_valid
            && state.radix.chain_nodes.len() + state.radix.free_nodes.len()
                == self.layers[layer].len()
            && state.radix.chain_nodes.windows(2).all(|pair| {
                self.compare_for_merge(state, pair[0], pair[1]) != std::cmp::Ordering::Greater
            });
        if !valid {
            sort_layer_by_barycenter(
                &mut self.layers[layer],
                &state.barycenters,
                &self.aux_nodes,
                &state.aux_barycenters,
                original_count,
                &mut state.radix,
            );
            return;
        }
        let mut free_nodes = std::mem::take(&mut state.radix.free_nodes);
        sort_layer_by_barycenter(
            &mut free_nodes,
            &state.barycenters,
            &self.aux_nodes,
            &state.aux_barycenters,
            original_count,
            &mut state.radix,
        );
        state.radix.free_nodes = free_nodes;
        state.radix.merged_nodes.clear();
        state.radix.merged_nodes.reserve(self.layers[layer].len());
        let mut chain_index = 0;
        let mut free_index = 0;
        while chain_index < state.radix.chain_nodes.len()
            && free_index < state.radix.free_nodes.len()
        {
            let chain = state.radix.chain_nodes[chain_index];
            let free = state.radix.free_nodes[free_index];
            if self.compare_for_merge(state, chain, free) != std::cmp::Ordering::Greater {
                state.radix.merged_nodes.push(chain);
                chain_index += 1;
            } else {
                state.radix.merged_nodes.push(free);
                free_index += 1;
            }
        }
        state
            .radix
            .merged_nodes
            .extend_from_slice(&state.radix.chain_nodes[chain_index..]);
        state
            .radix
            .merged_nodes
            .extend_from_slice(&state.radix.free_nodes[free_index..]);
        self.layers[layer].copy_from_slice(&state.radix.merged_nodes);
    }

    fn calculate_barycenters(&mut self, state: &mut State, layer: usize, forward: bool) {
        for node_index in 0..self.layers[layer].len() {
            let node = self.layers[layer][node_index];
            if self.is_aux_node(node) {
                let dummy = (node - self.nodes.len() as u32) as usize;
                let fixed = if forward {
                    self.dummy_source(dummy)
                } else {
                    self.dummy_target(dummy)
                };
                let mut summed_weight = port_rank(self, state, fixed as usize);
                let raw = self.random.next_float() as f32;
                summed_weight += (raw * RANDOM_AMOUNT - RANDOM_AMOUNT / 2.0) as f64;
                set_barycenter(self, state, node, Some(summed_weight / 1.0));
                continue;
            }
            let mut summed_weight = 0.0;
            let mut degree = 0;
            for port_index in 0..self.ports_of(node).len() {
                let port = self.ports_of(node).get(port_index).unwrap();
                if forward {
                    for edge in self.incoming(port) {
                        let fixed = self.edge(edge as usize).source;
                        summed_weight += port_rank(self, state, fixed as usize);
                        degree += 1;
                    }
                } else {
                    for edge in self.outgoing(port) {
                        let fixed = self.edge(edge as usize).target;
                        summed_weight += port_rank(self, state, fixed as usize);
                        degree += 1;
                    }
                }
            }
            let barycenter = if degree > 0 {
                let raw = self.random.next_float() as f32;
                summed_weight += (raw * RANDOM_AMOUNT - RANDOM_AMOUNT / 2.0) as f64;
                Some(summed_weight / degree as f64)
            } else {
                None
            };
            set_barycenter(self, state, node, barycenter);
        }
    }

    fn distribute_ports(&mut self, state: &mut State, layer: usize, forward: bool) {
        let is_start = (forward && layer == 0) || (!forward && layer + 1 == self.layers.len());
        let side = if forward {
            PortSide::West
        } else {
            PortSide::East
        };
        if is_start {
            for index in 0..self.layers[layer].len() {
                let node = self.layers[layer][index];
                self.distribute_node_ports(state, node, side);
            }
            return;
        }

        let fixed = if forward { layer - 1 } else { layer + 1 };
        self.calculate_port_ranks(state, fixed, forward);
        for index in 0..self.layers[layer].len() {
            let node = self.layers[layer][index];
            self.distribute_node_ports(state, node, side);
        }
        self.calculate_port_ranks(state, layer, !forward);
        for index in 0..self.layers[fixed].len() {
            let node = self.layers[fixed][index];
            self.distribute_node_ports(state, node, side.opposed());
        }
    }

    fn calculate_port_ranks(&mut self, state: &mut State, layer: usize, outputs: bool) {
        let rank_map = prepare_rank_layer(self, state, layer);
        let mut rank_sum = 0.0;
        for node_index in 0..self.layers[layer].len() {
            let node = self.layers[layer][node_index];
            if self.is_aux_node(node) {
                let dummy = (node - self.nodes.len() as u32) as usize;
                let rank = if state.node_relative {
                    rank_sum + 0.5
                } else {
                    rank_sum + 1.0
                };
                state.rank_maps[rank_map].insert(dummy as u32, rank as f32);
                rank_sum += 1.0;
                continue;
            }
            let port_count = self.ports_of(node).len();
            let count = self
                .ports_of(node)
                .iter()
                .filter(|&port| {
                    if outputs {
                        !self.outgoing(port).is_empty()
                    } else {
                        !self.incoming(port).is_empty()
                    }
                })
                .count();
            if state.node_relative {
                if count > 0 {
                    let increment = 1.0 / (count as f64 + 1.0);
                    if outputs {
                        let mut position = rank_sum + increment;
                        for port_index in 0..port_count {
                            let port = self.ports_of(node).get(port_index).unwrap();
                            if !self.outgoing(port).is_empty() {
                                set_port_rank(self, state, port as usize, f32t(position));
                                position += increment;
                            }
                        }
                    } else {
                        let mut position = rank_sum + 1.0 - increment;
                        for port_index in 0..port_count {
                            let port = self.ports_of(node).get(port_index).unwrap();
                            if !self.incoming(port).is_empty() {
                                set_port_rank(self, state, port as usize, f32t(position));
                                position -= increment;
                            }
                        }
                    }
                }
                rank_sum += 1.0;
            } else {
                if outputs {
                    let mut position = 0.0;
                    for port_index in 0..port_count {
                        let port = self.ports_of(node).get(port_index).unwrap();
                        if !self.outgoing(port).is_empty() {
                            position += 1.0;
                            set_port_rank(self, state, port as usize, f32t(rank_sum + position));
                        }
                    }
                } else {
                    let mut position = rank_sum + count as f64;
                    for port_index in 0..port_count {
                        let port = self.ports_of(node).get(port_index).unwrap();
                        if !self.incoming(port).is_empty() {
                            set_port_rank(self, state, port as usize, f32t(position));
                            position -= 1.0;
                        }
                    }
                }
                rank_sum += count as f64;
            }
        }
    }

    fn distribute_node_ports(&mut self, state: &mut State, node: u32, side: PortSide) {
        if self.is_aux_node(node) {
            return;
        }
        let ports = self.ports_of(node).to_vec();
        for &port in &ports {
            let outgoing = self.outgoing(port);
            let incoming = self.incoming(port);
            let degree = outgoing.len() + incoming.len();
            if degree == 0 {
                continue;
            }
            let mut sum = 0.0f32;
            for edge in outgoing {
                let target = self.edge(edge as usize).target;
                sum += port_rank(self, state, target as usize) as f32;
            }
            for edge in incoming {
                let source = self.edge(edge as usize).source;
                sum -= port_rank(self, state, source as usize) as f32;
            }
            state.port_barycenter[port as usize] = (sum / degree as f32) as f64;
        }
        for selected_side in [PortSide::East, PortSide::West] {
            if selected_side != side {
                continue;
            }
            let mut selected: Vec<u32> = ports
                .iter()
                .copied()
                .filter(|&port| self.port_side_of(port as usize) == selected_side)
                .collect();
            let barycenters = &state.port_barycenter;
            java_tim_sort(&mut selected, |&first, &second| {
                let first_bary = barycenters[first as usize];
                let second_bary = barycenters[second as usize];
                compare_port_barycenters(first_bary, second_bary) as i32
            });
            let mut index = 0;
            for (position, &port) in ports.iter().enumerate() {
                if self.port_side_of(port as usize) == selected_side {
                    self.ports_of_mut(node)[position] = selected[index];
                    index += 1;
                }
            }
        }
    }

    fn count_crossings(&mut self, state: &mut State) -> i32 {
        let mut total = 0;
        for layer in 0..self.layers.len().saturating_sub(1) {
            let count = if state.hyperedge_layers[layer] {
                self.count_hyperedge_crossings(state, layer)
            } else {
                self.count_pairwise_crossings(state, layer)
            };
            total += count;
        }
        total
    }

    fn count_pairwise_crossings(&mut self, state: &mut State, layer: usize) -> i32 {
        let mut right_count = 0i32;
        for node_index in (0..self.layers[layer + 1].len()).rev() {
            let node = self.layers[layer + 1][node_index];
            if self.is_aux_node(node) {
                self.aux_nodes[(node - self.nodes.len() as u32) as usize].scratch = right_count;
                right_count += 1;
                continue;
            }
            for port_index in 0..self.ports_of(node).len() {
                let port = self.ports_of(node).get(port_index).unwrap();
                if self.port_side_of(port as usize) == PortSide::West
                    && !self.incoming(port).is_empty()
                {
                    set_target_position(self, state, port as usize, right_count);
                    right_count += 1;
                }
            }
        }
        // Most layers in the target graphs are already ordered. Avoid the
        // Fenwick tree entirely in that case; equal positions do not cross.
        let mut previous_position = i32::MIN;
        let mut ordered = true;
        'ordered: for node_index in 0..self.layers[layer].len() {
            let node = self.layers[layer][node_index];
            if self.is_aux_node(node) {
                let target = self.dummy_target((node - self.nodes.len() as u32) as usize);
                let position = target_position(self, state, target as usize);
                if position >= 0 {
                    if position > previous_position {
                        ordered = false;
                        break 'ordered;
                    }
                    previous_position = position;
                }
                continue;
            }
            for port in self.ports_of(node) {
                if self.port_side_of(port as usize) != PortSide::East {
                    continue;
                }
                for edge in self.outgoing(port) {
                    let position =
                        target_position(self, state, self.edge(edge as usize).target as usize);
                    if position < 0 {
                        continue;
                    }
                    if position > previous_position {
                        ordered = false;
                        break 'ordered;
                    }
                    previous_position = position;
                }
            }
        }
        if ordered {
            return 0;
        }
        state.inversion_values.clear();
        for node_index in 0..self.layers[layer].len() {
            let node = self.layers[layer][node_index];
            if self.is_aux_node(node) {
                let target = self.dummy_target((node - self.nodes.len() as u32) as usize);
                let position = target_position(self, state, target as usize);
                if position >= 0 {
                    state.inversion_values.push(position.wrapping_neg());
                }
                continue;
            }
            for port_index in 0..self.ports_of(node).len() {
                let port = self.ports_of(node).get(port_index).unwrap();
                if self.port_side_of(port as usize) != PortSide::East {
                    continue;
                }
                for edge in self.outgoing(port) {
                    let target = self.edge(edge as usize).target;
                    let position = target_position(self, state, target as usize);
                    if position >= 0 {
                        state.inversion_values.push(position.wrapping_neg());
                    }
                }
            }
        }
        state
            .inversion_scratch
            .resize(state.inversion_values.len(), 0);
        count_inversions(&mut state.inversion_values, &mut state.inversion_scratch)
    }

    fn count_hyperedge_crossings(&mut self, state: &mut State, layer: usize) -> i32 {
        if state.caches[layer].is_none() {
            state.caches[layer] = Some(build_hyperedge_cache(self, layer));
        }
        let cache = state.caches[layer].clone().unwrap();
        if cache.left_offsets.len() <= 2 {
            return 0;
        }
        let mut source_count = 0i32;
        for node_index in 0..self.layers[layer].len() {
            let node = self.layers[layer][node_index];
            for port_index in 0..self.ports_of(node).len() {
                let port = self.ports_of(node).get(port_index).unwrap();
                if self.port_side_of(port as usize) == PortSide::East
                    && !self.outgoing(port).is_empty()
                {
                    set_target_position(self, state, port as usize, source_count);
                    source_count += 1;
                }
            }
        }
        if source_count == 0 {
            return 0;
        }
        let mut target_count = 0i32;
        for node_index in 0..self.layers[layer + 1].len() {
            let node = self.layers[layer + 1][node_index];
            let mut other_inputs = 0i32;
            for port_index in (0..self.ports_of(node).len()).rev() {
                let port = self.ports_of(node).get(port_index).unwrap();
                if !self.incoming(port).is_empty() {
                    set_target_position(self, state, port as usize, target_count + other_inputs);
                    other_inputs += 1;
                }
            }
            target_count += other_inputs;
        }
        if target_count == 0 {
            return 0;
        }

        state.he_keys.clear();
        state.left_corners.clear();
        state.right_corners.clear();
        let hyperedges = cache.left_offsets.len() - 1;
        for hyperedge in 0..hyperedges {
            let mut upper_left = source_count;
            let mut lower_left = 0;
            for &port in &cache.left_ports
                [cache.left_offsets[hyperedge] as usize..cache.left_offsets[hyperedge + 1] as usize]
            {
                let position = target_position(self, state, port as usize);
                upper_left = upper_left.min(position);
                lower_left = lower_left.max(position);
            }
            let mut upper_right = target_count;
            let mut lower_right = 0;
            for &port in &cache.right_ports[cache.right_offsets[hyperedge] as usize
                ..cache.right_offsets[hyperedge + 1] as usize]
            {
                let position = target_position(self, state, port as usize);
                upper_right = upper_right.min(position);
                lower_right = lower_right.max(position);
            }
            state.he_keys.push((upper_left, upper_right));
            state.left_corners.push(Corner {
                primary: upper_left,
                secondary: lower_left,
                hyperedge,
                close: false,
            });
            state.left_corners.push(Corner {
                primary: lower_left,
                secondary: upper_left,
                hyperedge,
                close: true,
            });
            state.right_corners.push(Corner {
                primary: upper_right,
                secondary: lower_right,
                hyperedge,
                close: false,
            });
            state.right_corners.push(Corner {
                primary: lower_right,
                secondary: upper_right,
                hyperedge,
                close: true,
            });
        }

        state.he_keys.sort_unstable();
        let first_index = (target_count as usize).next_power_of_two();
        state.tree.clear();
        state.tree.resize(first_index * 2, 0);
        let mut crossings = 0i32;
        for &(_, upper_right) in &state.he_keys {
            let mut index = upper_right as usize + first_index;
            state.tree[index] += 1;
            while index > 1 {
                let mask = ((index & 1) as i32) - 1;
                crossings += state.tree[index ^ 1] & mask;
                index >>= 1;
                state.tree[index] += 1;
            }
        }
        crossings += count_overlap(&mut state.left_corners);
        crossings += count_overlap(&mut state.right_corners);
        crossings
    }
}

fn has_hyperedges(compact: &CompactGraph, layer: usize) -> bool {
    compact.layers[layer].iter().any(|&node| {
        compact.ports_of(node).iter().any(|port| {
            compact.port_side_of(port as usize) == PortSide::East
                && compact.outgoing(port).len() > 1
        })
    }) || compact.layers[layer + 1].iter().any(|&node| {
        compact.ports_of(node).iter().any(|port| {
            compact.port_side_of(port as usize) == PortSide::West
                && compact.incoming(port).len() > 1
        })
    })
}

fn build_hyperedge_cache(compact: &CompactGraph, layer: usize) -> HyperedgeCache {
    let mut visited = vec![false; compact.port_count()];
    let mut left_offsets = vec![0];
    let mut right_offsets = vec![0];
    let mut left_ports = Vec::new();
    let mut right_ports = Vec::new();
    for &node in compact.layers[layer].iter() {
        for start in compact.ports_of(node) {
            if visited[start as usize] || compact.outgoing(start).is_empty() {
                continue;
            }
            let mut stack = vec![start];
            visited[start as usize] = true;
            while let Some(port) = stack.pop() {
                if compact
                    .node(compact.port_owner_of(port as usize) as usize)
                    .layer as usize
                    == layer
                {
                    left_ports.push(port);
                } else {
                    right_ports.push(port);
                }
                for edge in compact.outgoing(port).iter().chain(compact.incoming(port)) {
                    let edge = compact.edge(edge as usize);
                    for neighbor in [edge.source, edge.target] {
                        if !visited[neighbor as usize] {
                            visited[neighbor as usize] = true;
                            stack.push(neighbor);
                        }
                    }
                }
            }
            left_offsets.push(left_ports.len() as u32);
            right_offsets.push(right_ports.len() as u32);
        }
    }
    HyperedgeCache {
        left_offsets,
        left_ports,
        right_offsets,
        right_ports,
    }
}

fn count_overlap(corners: &mut [Corner]) -> i32 {
    corners.sort_unstable_by_key(|corner| {
        (
            corner.primary,
            corner.secondary,
            corner.hyperedge,
            corner.close,
        )
    });
    let mut crossings = 0;
    let mut open = 0;
    for corner in corners {
        if corner.close {
            open -= 1;
            crossings += open;
        } else {
            open += 1;
        }
    }
    crossings
}

fn count_inversions(values: &mut [i32], scratch: &mut [i32]) -> i32 {
    const RUN: usize = 32;
    let mut total = 0i32;
    for run in values.chunks_mut(RUN) {
        for index in 1..run.len() {
            let value = run[index];
            let mut cursor = index;
            while cursor > 0 && run[cursor - 1] > value {
                run[cursor] = run[cursor - 1];
                cursor -= 1;
                total = total.wrapping_add(1);
            }
            run[cursor] = value;
        }
    }

    let mut source = values;
    let mut target = scratch;
    let mut width = RUN;
    while width < source.len() {
        for start in (0..source.len()).step_by(width * 2) {
            let middle = (start + width).min(source.len());
            let end = (start + width * 2).min(source.len());
            let mut left = start;
            let mut right = middle;
            let mut output = start;
            while left < middle && right < end {
                if source[right] < source[left] {
                    target[output] = source[right];
                    right += 1;
                    total = total.wrapping_add((middle - left) as i32);
                } else {
                    target[output] = source[left];
                    left += 1;
                }
                output += 1;
            }
            while left < middle {
                target[output] = source[left];
                left += 1;
                output += 1;
            }
            while right < end {
                target[output] = source[right];
                right += 1;
                output += 1;
            }
        }
        std::mem::swap(&mut source, &mut target);
        width = width.saturating_mul(2);
    }
    total
}

fn f32t(value: f64) -> f64 {
    (value as f32) as f64
}

fn compare_optional_barycenters(first: Option<f64>, second: Option<f64>) -> std::cmp::Ordering {
    match (first, second) {
        (Some(first), Some(second)) => first
            .partial_cmp(&second)
            .unwrap_or(std::cmp::Ordering::Equal),
        (Some(_), None) => std::cmp::Ordering::Less,
        (None, Some(_)) => std::cmp::Ordering::Greater,
        (None, None) => std::cmp::Ordering::Equal,
    }
}

fn compare_port_barycenters(first: f64, second: f64) -> std::cmp::Ordering {
    if first == 0.0 {
        if second == 0.0 {
            std::cmp::Ordering::Equal
        } else {
            std::cmp::Ordering::Less
        }
    } else if second == 0.0 {
        std::cmp::Ordering::Greater
    } else {
        first
            .partial_cmp(&second)
            .unwrap_or(std::cmp::Ordering::Equal)
    }
}

fn fill_unknown_barycenters(
    compact: &mut CompactGraph,
    state: &mut State,
    layer: usize,
    pre_ordered: bool,
) {
    if pre_ordered {
        let mut last = -1.0;
        for index in 0..compact.layers[layer].len() {
            let node = compact.layers[layer][index];
            let mut value = barycenter(compact, state, node);
            if value.is_none() {
                let mut next = last + 1.0;
                for &next_node in compact.layers[layer].iter().skip(index + 1) {
                    if let Some(next_bary) = barycenter(compact, state, next_node) {
                        next = next_bary;
                        break;
                    }
                }
                let computed = (last + next) / 2.0;
                value = Some(computed);
                set_barycenter(compact, state, node, value);
            }
            if let Some(value) = value {
                last = value;
            }
        }
        return;
    }

    let mut maximum = 0.0f64;
    let mut any_unknown = false;
    for &node in compact.layers[layer].iter() {
        if let Some(barycenter) = barycenter(compact, state, node) {
            maximum = maximum.max(barycenter);
        } else {
            any_unknown = true;
        }
    }
    if !any_unknown {
        return;
    }
    maximum += 2.0;
    for node_index in 0..compact.layers[layer].len() {
        let node = compact.layers[layer][node_index];
        if barycenter(compact, state, node).is_none() {
            let value = compact.random.next_float() * maximum - 1.0;
            set_barycenter(compact, state, node, Some(value));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn radix_barycenter_order_matches_tim_sort() {
        let base = [
            Some(-0.0),
            None,
            Some(0.0),
            Some(-1.0),
            Some(1.0),
            Some(f64::INFINITY),
            Some(f64::NEG_INFINITY),
            Some(-0.0),
            None,
            Some(0.0),
        ];
        let values = base.iter().cycle().take(40).copied().collect::<Vec<_>>();
        let original = values
            .iter()
            .map(|&barycenter| BarycenterState { barycenter })
            .collect::<Vec<_>>();
        let mut expected = (0..values.len() as u32).collect::<Vec<_>>();
        java_tim_sort(&mut expected, |&first, &second| {
            compare_optional_barycenters(
                original[first as usize].barycenter,
                original[second as usize].barycenter,
            ) as i32
        });
        let mut actual = (0..values.len() as u32).collect::<Vec<_>>();
        sort_layer_by_barycenter(
            &mut actual,
            &original,
            &[],
            &[],
            values.len(),
            &mut RadixScratch::default(),
        );
        assert_eq!(actual, expected);
    }

    #[test]
    fn merge_inversion_count_matches_naive_count() {
        let cases = [
            Vec::new(),
            vec![1],
            vec![2, 1, 2, 0, 2, 1, 0],
            (0..100).rev().collect::<Vec<_>>(),
            (0..100)
                .map(|index| (index * 37 + 11) % 17)
                .collect::<Vec<_>>(),
        ];
        for mut values in cases {
            let mut expected = 0i32;
            for left in 0..values.len() {
                for right in left + 1..values.len() {
                    if values[right] < values[left] {
                        expected = expected.wrapping_add(1);
                    }
                }
            }
            let mut scratch = vec![0; values.len()];
            assert_eq!(
                count_inversions(&mut values, &mut scratch),
                expected,
                "values: {values:?}"
            );
        }
    }
}
