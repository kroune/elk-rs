use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::rc::Rc;

use org_eclipse_elk_graph::org::eclipse::elk::graph::{
    ElkConnectableShapeRef, ElkEdgeRef, ElkGraphElementRef, ElkLabelRef, ElkNodeRef, ElkPortRef,
};

use crate::org::eclipse::elk::alg::layered::graph::transform::elk_graph_importer::ElkGraphImporter;
use crate::org::eclipse::elk::alg::layered::graph::transform::elk_graph_layout_transferrer::ElkGraphLayoutTransferrer;
use crate::org::eclipse::elk::alg::layered::graph::transform::IGraphTransformer;
use crate::org::eclipse::elk::alg::layered::graph::{LEdgeRef, LGraphRef};
use crate::org::eclipse::elk::alg::layered::options::internal_properties::OriginId;

#[derive(Default)]
pub struct OriginStore {
    elements: Vec<ElkGraphElementRef>,
    index: FxHashMap<usize, OriginId>,
    ledges: FxHashMap<OriginId, LEdgeRef>,
}

impl OriginStore {
    pub fn new() -> Self {
        OriginStore {
            elements: Vec::new(),
            index: FxHashMap::default(),
            ledges: FxHashMap::default(),
        }
    }

    pub fn store(&mut self, element: ElkGraphElementRef) -> OriginId {
        let key = element_key(&element);
        if let Some(existing) = self.index.get(&key) {
            return *existing;
        }
        let id = self.elements.len();
        self.elements.push(element);
        self.index.insert(key, id);
        id
    }

    pub fn get_id(&self, element: &ElkGraphElementRef) -> Option<OriginId> {
        let key = element_key(element);
        self.index.get(&key).cloned()
    }

    pub fn get(&self, id: OriginId) -> Option<ElkGraphElementRef> {
        self.elements.get(id).cloned()
    }

    pub fn get_node(&self, id: OriginId) -> Option<ElkNodeRef> {
        match self.get(id) {
            Some(ElkGraphElementRef::Node(node)) => Some(node),
            _ => None,
        }
    }

    pub fn get_port(&self, id: OriginId) -> Option<ElkPortRef> {
        match self.get(id) {
            Some(ElkGraphElementRef::Port(port)) => Some(port),
            _ => None,
        }
    }

    pub fn get_edge(&self, id: OriginId) -> Option<ElkEdgeRef> {
        match self.get(id) {
            Some(ElkGraphElementRef::Edge(edge)) => Some(edge),
            _ => None,
        }
    }

    pub fn retain_self_loops(&mut self) {
        self.elements.retain(|element| match element {
            ElkGraphElementRef::Edge(edge) => {
                let (source, target) = {
                    let edge = edge.borrow_mut();
                    let source = edge.sources_ro().iter().next();
                    let target = edge.targets_ro().iter().next();
                    (source, target)
                };
                match (source, target) {
                    (
                        Some(ElkConnectableShapeRef::Node(source)),
                        Some(ElkConnectableShapeRef::Node(target)),
                    ) => Rc::ptr_eq(&source, &target),
                    (
                        Some(ElkConnectableShapeRef::Port(source)),
                        Some(ElkConnectableShapeRef::Port(target)),
                    ) => Rc::ptr_eq(&source, &target),
                    _ => false,
                }
            }
            _ => true,
        });
        self.ledges.retain(|_, edge| {
            let edge = edge.lock();
            edge.source_node_ptr_cached() == edge.target_node_ptr_cached()
        });
    }

    pub fn clear_for_positions(&mut self) {
        self.elements.clear();
        self.index.clear();
        self.ledges.clear();
    }

    pub fn get_label(&self, id: OriginId) -> Option<ElkLabelRef> {
        match self.get(id) {
            Some(ElkGraphElementRef::Label(label)) => Some(label),
            _ => None,
        }
    }

    pub fn register_ledge(&mut self, id: OriginId, edge: LEdgeRef) {
        self.ledges.insert(id, edge);
    }

    pub fn get_ledge(&self, id: OriginId) -> Option<LEdgeRef> {
        self.ledges.get(&id).cloned()
    }
}

fn element_key(element: &ElkGraphElementRef) -> usize {
    match element {
        ElkGraphElementRef::Node(node) => Rc::as_ptr(node) as usize,
        ElkGraphElementRef::Port(port) => Rc::as_ptr(port) as usize,
        ElkGraphElementRef::Edge(edge) => Rc::as_ptr(edge) as usize,
        ElkGraphElementRef::Label(label) => Rc::as_ptr(label) as usize,
    }
}

pub struct ElkGraphTransformer {
    origin_store: Rc<RefCell<OriginStore>>,
}

impl ElkGraphTransformer {
    pub fn new() -> Self {
        ElkGraphTransformer {
            origin_store: Rc::new(RefCell::new(OriginStore::new())),
        }
    }
}

impl Default for ElkGraphTransformer {
    fn default() -> Self {
        Self::new()
    }
}

impl IGraphTransformer<ElkNodeRef> for ElkGraphTransformer {
    fn import_graph(&mut self, graph: &ElkNodeRef) -> LGraphRef {
        let layered_graph = {
            let mut origin_store = self.origin_store.borrow_mut();
            let mut importer = ElkGraphImporter::new(&mut origin_store);
            importer.import_graph(graph)
        };
        if crate::org::eclipse::elk::alg::layered::compact::positions_output_enabled() {
            crate::org::eclipse::elk::alg::layered::compact::set_positions_root(graph.clone());
            crate::org::eclipse::elk::alg::layered::compact::set_positions_origin_store(
                self.origin_store.clone(),
            );
        }
        layered_graph
    }

    fn apply_layout(&mut self, layered_graph: &LGraphRef) {
        let origin_store = self.origin_store.borrow();
        let transferrer = ElkGraphLayoutTransferrer::new(&origin_store);
        transferrer.apply_layout(layered_graph);
    }
}
