import EmbeddedSphere

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads

/-- Euclidean compactness and regular closedness alone. -/
structure ClosedBody (K : Set X) : Prop where
  compact : IsCompact K
  solid : closure (interior K) = K

/-- A region selected directly by its geometric skin.
Existence and uniqueness are separate conclusions. -/
def enclosed (B : Finset Tuple) : Set X :=
  ⋃₀ {K | ClosedBody K ∧ frontier K = carrier B}

/-- A topological hypothesis for the construction in the absence of a
three-manifold chart. The last field refers to the whole solid. -/
structure Puncturable (K : Set X) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  solid : closure (interior K) = K
  remove_finite : ∀ T : Set X, T.Finite → IsPreconnected (K \ T)

end PolyHex.Prescribed.Unnumbered.PL
