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

struct State {
    port_ranks: Vec<f64>,
    port_barycenter: Vec<f64>,
    barycenters: Vec<BarycenterState>,
    node_relative: bool,
    currently_best: Option<OrderSnapshot>,
    hyperedge_layers: Vec<bool>,
    caches: Vec<Option<HyperedgeCache>>,
    positions: Vec<i32>,
    tree: Vec<i32>,
    he_keys: Vec<(i32, i32)>,
    left_corners: Vec<Corner>,
    right_corners: Vec<Corner>,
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
        node_relative,
        currently_best: None,
        hyperedge_layers,
        caches: (0..cache_len).map(|_| None).collect(),
        positions: vec![0; compact.ports.len()],
        tree: Vec::new(),
        he_keys: Vec::new(),
        left_corners: Vec::new(),
        right_corners: Vec::new(),
    };
    compact.random.set_seed(random_seed);
    let mut best_crossings = i32::MAX;
    let mut best_order = None;
    for _ in 0..compact.thoroughness {
        let forward = compact.random.next_boolean();
        let crossings = compact.minimize_with_counter(&mut state, forward);
        if crossings < best_crossings {
            best_crossings = crossings;
            best_order = state.currently_best.clone();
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
    fn minimize_with_counter(&mut self, state: &mut State, mut forward: bool) -> i32 {
        self.randomize_first_layer(state, forward);
        self.sweep(state, forward, true);
        let mut crossings = self.count_crossings(state);
        loop {
            state.currently_best = Some(OrderSnapshot {
                layers: self.layers.clone(),
                ports: self.node_port_ids.clone(),
            });
            if crossings == 0 {
                return 0;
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
        for &node in &self.layers[layer] {
            let value = self.random.next_double();
            state.barycenters[node as usize] = BarycenterState {
                barycenter: Some(value),
            };
        }
        let barycenters = &state.barycenters;
        java_tim_sort(&mut self.layers[layer], |&first, &second| {
            let first_bary = barycenters[first as usize].barycenter;
            let second_bary = barycenters[second as usize].barycenter;
            compare_optional_barycenters(first_bary, second_bary) as i32
        });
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
        self.calculate_barycenters(state, layer, forward);
        fill_unknown_barycenters(self, state, layer, pre_ordered);
        let barycenters = &state.barycenters;
        java_tim_sort(&mut self.layers[layer], |&first, &second| {
            let first_bary = barycenters[first as usize].barycenter;
            let second_bary = barycenters[second as usize].barycenter;
            compare_optional_barycenters(first_bary, second_bary) as i32
        });
    }

    fn calculate_barycenters(&mut self, state: &mut State, layer: usize, forward: bool) {
        for &node in &self.layers[layer] {
            let mut summed_weight = 0.0;
            let mut degree = 0;
            for &port in self.ports_of(node as usize) {
                if forward {
                    for &edge in self.incoming(port) {
                        let fixed = self.edges[edge as usize].source;
                        summed_weight += state.port_ranks[fixed as usize];
                        degree += 1;
                    }
                } else {
                    for &edge in self.outgoing(port) {
                        let fixed = self.edges[edge as usize].target;
                        summed_weight += state.port_ranks[fixed as usize];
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
            state.barycenters[node as usize] = BarycenterState { barycenter };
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
        let mut rank_sum = 0.0;
        for &node in &self.layers[layer] {
            let ports = self.ports_of(node as usize);
            let count = ports
                .iter()
                .filter(|&&port| {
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
                        for &port in ports {
                            if !self.outgoing(port).is_empty() {
                                state.port_ranks[port as usize] = f32t(position);
                                position += increment;
                            }
                        }
                    } else {
                        let mut position = rank_sum + 1.0 - increment;
                        for &port in ports {
                            if !self.incoming(port).is_empty() {
                                state.port_ranks[port as usize] = f32t(position);
                                position -= increment;
                            }
                        }
                    }
                }
                rank_sum += 1.0;
            } else {
                if outputs {
                    let mut position = 0.0;
                    for &port in ports {
                        if !self.outgoing(port).is_empty() {
                            position += 1.0;
                            state.port_ranks[port as usize] = f32t(rank_sum + position);
                        }
                    }
                } else {
                    let mut position = rank_sum + count as f64;
                    for &port in ports {
                        if !self.incoming(port).is_empty() {
                            state.port_ranks[port as usize] = f32t(position);
                            position -= 1.0;
                        }
                    }
                }
                rank_sum += count as f64;
            }
        }
    }

    fn distribute_node_ports(&mut self, state: &mut State, node: u32, side: PortSide) {
        if self.nodes[node as usize].is_long_edge() {
            return;
        }
        let ports = self.ports_of(node as usize).to_vec();
        for &port in &ports {
            let outgoing = self.outgoing(port);
            let incoming = self.incoming(port);
            let degree = outgoing.len() + incoming.len();
            if degree == 0 {
                continue;
            }
            let mut sum = 0.0f32;
            for &edge in outgoing {
                let target = self.edges[edge as usize].target;
                sum += state.port_ranks[target as usize] as f32;
            }
            for &edge in incoming {
                let source = self.edges[edge as usize].source;
                sum -= state.port_ranks[source as usize] as f32;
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
                .filter(|&port| self.ports[port as usize].side == selected_side)
                .collect();
            let barycenters = &state.port_barycenter;
            java_tim_sort(&mut selected, |&first, &second| {
                let first_bary = barycenters[first as usize];
                let second_bary = barycenters[second as usize];
                compare_port_barycenters(first_bary, second_bary) as i32
            });
            let mut index = 0;
            for (position, &port) in ports.iter().enumerate() {
                if self.ports[port as usize].side == selected_side {
                    self.ports_of_mut(node as usize)[position] = selected[index];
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
        for &node in self.layers[layer + 1].iter().rev() {
            for &port in self.ports_of(node as usize) {
                if self.ports[port as usize].side == PortSide::West
                    && !self.incoming(port).is_empty()
                {
                    state.positions[port as usize] = right_count;
                    right_count += 1;
                }
            }
        }
        let tree_len = (right_count as usize + 1).next_power_of_two().max(2);
        state.tree.clear();
        state.tree.resize(tree_len * 2, 0);
        let mut crossings = 0;
        for &node in &self.layers[layer] {
            for &port in self.ports_of(node as usize) {
                if self.ports[port as usize].side != PortSide::East {
                    continue;
                }
                for &edge in self.outgoing(port) {
                    let target = self.edges[edge as usize].target;
                    let position = state.positions[target as usize];
                    if position >= 0 {
                        crossings += prefix_sum(&state.tree, position as usize);
                        add_one(&mut state.tree, position as usize + 1);
                    }
                }
            }
        }
        crossings
    }

    fn count_hyperedge_crossings(&mut self, state: &mut State, layer: usize) -> i32 {
        if state.caches[layer].is_none() {
            state.caches[layer] = Some(build_hyperedge_cache(self, layer));
        }
        let cache = state.caches[layer].as_ref().unwrap();
        if cache.left_offsets.len() <= 2 {
            return 0;
        }
        let mut source_count = 0i32;
        for &node in &self.layers[layer] {
            for &port in self.ports_of(node as usize) {
                if self.ports[port as usize].side == PortSide::East
                    && !self.outgoing(port).is_empty()
                {
                    state.positions[port as usize] = source_count;
                    source_count += 1;
                }
            }
        }
        if source_count == 0 {
            return 0;
        }
        let mut target_count = 0i32;
        for &node in &self.layers[layer + 1] {
            let mut other_inputs = 0i32;
            for &port in self.ports_of(node as usize).iter().rev() {
                if !self.incoming(port).is_empty() {
                    state.positions[port as usize] = target_count + other_inputs;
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
                let position = state.positions[port as usize];
                upper_left = upper_left.min(position);
                lower_left = lower_left.max(position);
            }
            let mut upper_right = target_count;
            let mut lower_right = 0;
            for &port in &cache.right_ports[cache.right_offsets[hyperedge] as usize
                ..cache.right_offsets[hyperedge + 1] as usize]
            {
                let position = state.positions[port as usize];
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
        compact.ports_of(node as usize).iter().any(|&port| {
            compact.ports[port as usize].side == PortSide::East && compact.outgoing(port).len() > 1
        })
    }) || compact.layers[layer + 1].iter().any(|&node| {
        compact.ports_of(node as usize).iter().any(|&port| {
            compact.ports[port as usize].side == PortSide::West && compact.incoming(port).len() > 1
        })
    })
}

fn build_hyperedge_cache(compact: &CompactGraph, layer: usize) -> HyperedgeCache {
    let mut visited = vec![false; compact.ports.len()];
    let mut left_offsets = vec![0];
    let mut right_offsets = vec![0];
    let mut left_ports = Vec::new();
    let mut right_ports = Vec::new();
    for &node in &compact.layers[layer] {
        for &start in compact.ports_of(node as usize) {
            if visited[start as usize] || compact.outgoing(start).is_empty() {
                continue;
            }
            let mut stack = vec![start];
            visited[start as usize] = true;
            while let Some(port) = stack.pop() {
                if compact.nodes[compact.ports[port as usize].owner as usize].layer as usize
                    == layer
                {
                    left_ports.push(port);
                } else {
                    right_ports.push(port);
                }
                for &edge in compact.outgoing(port).iter().chain(compact.incoming(port)) {
                    let edge = compact.edges[edge as usize];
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

fn prefix_sum(tree: &[i32], mut end: usize) -> i32 {
    let mut sum = 0;
    while end > 0 {
        sum += tree[end];
        end &= end - 1;
    }
    sum
}

fn add_one(tree: &mut [i32], mut index: usize) {
    while index < tree.len() {
        tree[index] += 1;
        index += index & index.wrapping_neg();
    }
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
            let mut value = state.barycenters[node as usize].barycenter;
            if value.is_none() {
                let mut next = last + 1.0;
                for &next_node in compact.layers[layer].iter().skip(index + 1) {
                    if let Some(next_bary) = state.barycenters[next_node as usize].barycenter {
                        next = next_bary;
                        break;
                    }
                }
                let computed = (last + next) / 2.0;
                value = Some(computed);
                state.barycenters[node as usize] = BarycenterState { barycenter: value };
            }
            if let Some(value) = value {
                last = value;
            }
        }
        return;
    }

    let mut maximum = 0.0f64;
    let mut any_unknown = false;
    for &node in &compact.layers[layer] {
        if let Some(barycenter) = state.barycenters[node as usize].barycenter {
            maximum = maximum.max(barycenter);
        } else {
            any_unknown = true;
        }
    }
    if !any_unknown {
        return;
    }
    maximum += 2.0;
    for &node in &compact.layers[layer] {
        if state.barycenters[node as usize].barycenter.is_none() {
            let value = compact.random.next_float() * maximum - 1.0;
            state.barycenters[node as usize] = BarycenterState {
                barycenter: Some(value),
            };
        }
    }
}
