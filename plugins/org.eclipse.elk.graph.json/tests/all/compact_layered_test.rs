use std::sync::Mutex;

use org_eclipse_elk_alg_layered::org::eclipse::elk::alg::layered::compact::COMPACT_LAYOUT_COUNT;
use serde_json::{json, Value};

use org_eclipse_elk_graph_json::org::eclipse::elk::graph::json::layout_api;

static ENVIRONMENT: Mutex<()> = Mutex::new(());

fn options() -> Value {
    json!({
        "elk.algorithm": "layered",
        "elk.direction": "DOWN",
        "elk.edgeRouting": "NONE",
        "elk.separateConnectedComponents": "true",
        "elk.layered.crossingMinimization.strategy": "LAYER_SWEEP",
        "elk.layered.nodePlacement.strategy": "LINEAR_SEGMENTS",
        "elk.layered.thoroughness": "7",
        "elk.layered.randomizationSeed": "1",
        "elk.spacing.nodeNode": "30",
        "elk.layered.spacing.nodeNodeBetweenLayers": "76",
        "org.eclipse.elk.alg.layered.crossingMinimization.greedySwitch.type": "OFF"
    })
}

fn assert_generic_matches_compact(graph: Value) {
    let _exclusive = ENVIRONMENT.lock().unwrap();
    std::env::set_var("ELK_DISABLE_COMPACT_LAYOUT", "1");
    let graph_json = graph.to_string();
    let generic = layout_api::layout_json(&graph_json, "{}").unwrap();
    let mut generic_positions = Vec::new();
    layout_api::layout_positions_json_into(&graph_json, "{}", &mut generic_positions).unwrap();

    std::env::remove_var("ELK_DISABLE_COMPACT_LAYOUT");
    let before = COMPACT_LAYOUT_COUNT.load(std::sync::atomic::Ordering::Relaxed);
    let compact = layout_api::layout_json(&graph_json, "{}").unwrap();
    let mut compact_positions = Vec::new();
    layout_api::layout_positions_json_into(&graph_json, "{}", &mut compact_positions).unwrap();

    assert!(
        COMPACT_LAYOUT_COUNT.load(std::sync::atomic::Ordering::Relaxed) > before,
        "the compact path was not selected"
    );
    assert_eq!(compact_positions, generic_positions);
    assert_eq!(compact, generic);
}

fn assert_generic_only(graph: Value) {
    let _exclusive = ENVIRONMENT.lock().unwrap();
    let graph_json = graph.to_string();
    std::env::remove_var("ELK_DISABLE_COMPACT_LAYOUT");
    let before = COMPACT_LAYOUT_COUNT.load(std::sync::atomic::Ordering::Relaxed);
    let actual = layout_api::layout_json(&graph_json, "{}").unwrap();
    let mut actual_positions = Vec::new();
    layout_api::layout_positions_json_into(&graph_json, "{}", &mut actual_positions).unwrap();
    assert_eq!(
        COMPACT_LAYOUT_COUNT.load(std::sync::atomic::Ordering::Relaxed),
        before,
        "an unsupported configuration selected compact layout"
    );

    std::env::set_var("ELK_DISABLE_COMPACT_LAYOUT", "1");
    let expected = layout_api::layout_json(&graph_json, "{}").unwrap();
    let mut expected_positions = Vec::new();
    layout_api::layout_positions_json_into(&graph_json, "{}", &mut expected_positions).unwrap();
    std::env::remove_var("ELK_DISABLE_COMPACT_LAYOUT");
    assert_eq!(actual, expected);
    assert_eq!(actual_positions, expected_positions);
}

fn chain_graph() -> Value {
    json!({
        "id": "root",
        "layoutOptions": options(),
        "children": (0..4).map(|id| json!({"id": id.to_string(), "width": 20, "height": 20})).collect::<Vec<_>>(),
        "edges": ([(0, 1), (1, 2), (2, 3), (0, 3)]).into_iter().enumerate().map(|(index, (source, target))|
            json!({"id": format!("e{index}"), "sources": [source.to_string()], "targets": [target.to_string()]})).collect::<Vec<_>>()
    })
}

#[test]
fn compact_disconnected_components_match_generic_byte_for_byte() {
    assert_generic_matches_compact(json!({
        "id": "root",
        "layoutOptions": options(),
        "children": (0..4).map(|id| json!({"id": id.to_string(), "width": 20, "height": 20})).collect::<Vec<_>>(),
        "edges": [
            json!({"id": "e0", "sources": ["0"], "targets": ["1"]}),
            json!({"id": "e1", "sources": ["2"], "targets": ["3"]})
        ]
    }));
}

#[test]
fn compact_diamond_matches_generic_byte_for_byte() {
    assert_generic_matches_compact(json!({
        "id": "root",
        "layoutOptions": options(),
        "children": (0..4).map(|id| json!({"id": id.to_string(), "width": 20, "height": 20})).collect::<Vec<_>>(),
        "edges": ([(0, 1), (0, 2), (1, 3), (2, 3)]).into_iter().enumerate().map(|(index, (source, target))|
            json!({"id": format!("e{index}"), "sources": [source.to_string()], "targets": [target.to_string()]})).collect::<Vec<_>>()
    }));
}

#[test]
fn reversed_cycle_edges_match_generic_byte_for_byte() {
    assert_generic_matches_compact(json!({
        "id": "root",
        "layoutOptions": options(),
        "children": [
            {"id": "0", "width": 20, "height": 20},
            {"id": "1", "width": 20, "height": 20}
        ],
        "edges": [
            {"id": "forward", "sources": ["0"], "targets": ["1"]},
            {"id": "backward", "sources": ["1"], "targets": ["0"]}
        ]
    }));
}

#[test]
fn self_loops_match_generic_byte_for_byte() {
    let mut graph = chain_graph();
    graph["edges"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id": "loop", "sources": ["1"], "targets": ["1"]}));
    assert_generic_matches_compact(graph);
}

#[test]
fn self_loop_on_source_matches_generic_byte_for_byte() {
    let mut graph = chain_graph();
    graph["edges"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id": "loop0", "sources": ["0"], "targets": ["0"]}));
    assert_generic_matches_compact(graph);
}

#[test]
fn multiple_self_loops_on_middle_match_generic_byte_for_byte() {
    let mut graph = chain_graph();
    graph["edges"].as_array_mut().unwrap().extend([
        json!({"id": "loop1a", "sources": ["1"], "targets": ["1"]}),
        json!({"id": "loop1b", "sources": ["1"], "targets": ["1"]}),
    ]);
    assert_generic_matches_compact(graph);
}

#[test]
fn reversed_long_edge_cycle_match_generic_byte_for_byte() {
    let mut graph = chain_graph();
    graph["edges"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id": "cycle", "sources": ["2"], "targets": ["1"]}));
    assert_generic_matches_compact(graph);
}

#[test]
fn self_loop_and_reversed_long_edge_cycle_match_generic_byte_for_byte() {
    let mut graph = chain_graph();
    graph["edges"].as_array_mut().unwrap().extend([
        json!({"id": "loop", "sources": ["1"], "targets": ["1"]}),
        json!({"id": "cycle", "sources": ["2"], "targets": ["1"]}),
    ]);
    assert_generic_matches_compact(graph);
}

#[test]
fn additional_processing_strategies_stay_on_the_generic_pipeline() {
    let cases = [
        (
            "org.eclipse.elk.alg.layered.portSortingStrategy",
            json!("PORT_DEGREE"),
        ),
        (
            "org.eclipse.elk.alg.layered.considerModelOrder.strategy",
            json!("NODES_AND_EDGES"),
        ),
        (
            "org.eclipse.elk.alg.layered.crossingMinimization.forceNodeModelOrder",
            json!(true),
        ),
        ("org.eclipse.elk.interactiveLayout", json!(true)),
        (
            "org.eclipse.elk.alg.layered.highDegreeNodes.treatment",
            json!(true),
        ),
        (
            "org.eclipse.elk.alg.layered.crossingMinimization.semiInteractive",
            json!(true),
        ),
        (
            "org.eclipse.elk.alg.layered.layerUnzipping.strategy",
            json!("ALTERNATING"),
        ),
        (
            "org.eclipse.elk.alg.layered.wrapping.strategy",
            json!("SINGLE_EDGE"),
        ),
    ];
    for (option, value) in cases {
        let mut graph = chain_graph();
        graph["layoutOptions"][option] = value;
        assert_generic_only(graph);
    }
}

#[test]
fn layer_constraints_stay_on_the_generic_pipeline() {
    let mut graph = chain_graph();
    graph["children"][1]["layoutOptions"] =
        json!({"org.eclipse.elk.alg.layered.layering.layerConstraint": "FIRST"});
    assert_generic_only(graph);

    let mut graph = chain_graph();
    graph["children"][1]["layoutOptions"] =
        json!({"org.eclipse.elk.alg.layered.layering.layerChoiceConstraint": 1});
    assert_generic_only(graph);
}

#[test]
fn mixed_compact_and_generic_components_match_generic_byte_for_byte() {
    let mut graph = chain_graph();
    graph["children"].as_array_mut().unwrap().extend([
        json!({"id": "generic", "width": 20, "height": 20, "individualSpacings": {"elk.spacing.nodeNode": "100"}}),
        json!({"id": "generic2", "width": 20, "height": 20}),
    ]);
    graph["edges"]
        .as_array_mut()
        .unwrap()
        .push(json!({"id": "genericEdge", "sources": ["generic"], "targets": ["generic2"]}));
    assert_generic_matches_compact(graph);
}

#[test]
fn compact_dense_hyperedges_match_generic_byte_for_byte() {
    let mut options = options();
    options["elk.mergeEdges"] = json!(true);
    let mut edges = (0..59)
        .map(|source| json!({"id": format!("chain{source}"), "sources": [source.to_string()], "targets": [(source + 1).to_string()]}))
        .collect::<Vec<_>>();
    let mut index = 0;
    for source in 0..59 {
        for target in source + 2..60 {
            if (source * 17 + target * 31) % 7 == 0 {
                edges.push(json!({"id": format!("e{index}"), "sources": [source.to_string()], "targets": [target.to_string()]}));
                index += 1;
            }
        }
    }
    assert_generic_matches_compact(json!({
        "id": "root",
        "layoutOptions": options,
        "children": (0..60).map(|id| json!({"id": id.to_string(), "width": 10 + id % 4 * 5, "height": 10 + id % 3 * 10})).collect::<Vec<_>>(),
        "edges": edges
    }));
}
