#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub enum EdgeRouting {
    Undefined,
    None,
    Polyline,
    Orthogonal,
    Splines,
}
