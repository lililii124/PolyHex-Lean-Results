import CornerCharts
import ReflexEdges

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads

/-- The incident faces lie on the boundary of one convex cone. Either
the cone or the region on its other side may be the solid. The finite
tests use only positions of vertices of original panels. -/
def CornerCone (B : Finset Tuple) (p : X) : Prop :=
  ∃ A : Set (X →ₗ[ℝ] ℝ), A.Finite ∧ (∃ w, ∀ L ∈ A, 0 < L w) ∧
    ∀ v ∈ B, p ∈ body v → (∃ L ∈ A, ∀ i, L (v i) = L p) ∧
      ∀ L ∈ A, ∀ i, L p ≤ L (v i)

/-- Neighbors in the input, including any edges along planar seams. -/
def adjacent (B : Finset Tuple) (p : X) := {y | Edge B {p,y}}

def TrivalentAt (B : Finset Tuple) (p : X) : Prop :=
  (adjacent B p).Finite ∧ (adjacent B p).ncard ≤ 3

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
