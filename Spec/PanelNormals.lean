import ClosedBodyUnique
import FlatTransport

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads

/-- A plane and its orientation can be checked at just the intersection
of the two open diagonals. The positive side is exterior. -/
structure NormalAtPanel (K : Set X) (v : Tuple) (L : X →ₗ[ℝ] ℝ) : Prop where
  nz : L ≠ 0
  flat : ∀ x ∈ body v, L x = L (v 0)
  center : ∃ c ∈ openSegment ℝ (v 0) (v 2) ∩ openSegment ℝ (v 1) (v 3),
    ∃ U : Set X, IsOpen U ∧ c ∈ U ∧ (∀ x ∈ U, L x < L c → x ∈ K) ∧
      ∀ x ∈ U, L c < L x → x ∉ K

def NormalList (K : Set X) (B : Finset Tuple) (L : Tuple → X →ₗ[ℝ] ℝ) : Prop :=
  ∀ v ∈ B, NormalAtPanel K v (L v)

def StrictSide (L : Tuple → X →ₗ[ℝ] ℝ) (v : Tuple) : Set X :=
  {z | L v z < L v (v 0)}

def Room (B : Finset Tuple) (L : Tuple → X →ₗ[ℝ] ℝ) : Set X :=
  ⋂ v ∈ B, StrictSide L v

def FourSides (B : Finset Tuple) (L : Tuple → X →ₗ[ℝ] ℝ) : Prop :=
  ∀ I : Finset Tuple, I ⊆ B → I.card ≤ 4 → (Room I L).Nonempty

end PolyHex.Prescribed.Unnumbered
