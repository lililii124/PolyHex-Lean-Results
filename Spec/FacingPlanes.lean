import ConeCorner

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads

/-- The ordered pair includes the diagonal, and a single direction must
work for all pairs. All vertex comparisons are non-strict. -/
def FacingPlanes (B : Finset Tuple) (p : X) : Prop :=
  ∃ d : X, ∀ v ∈ B, p ∈ body v → ∀ w ∈ B, p ∈ body w →
    ∃ L : X →ₗ[ℝ] ℝ, 0 < L d ∧ (∀ i, L p ≤ L (v i)) ∧ (∀ j, L (w j) ≤ L p)

theorem CornerCone.facing {B p} (c : CornerCone B p) : FacingPlanes B p := by
  obtain ⟨_,_,⟨d,pos⟩,h⟩ := c
  refine ⟨d,?_⟩
  intro v b m w t n
  obtain ⟨L,l,f⟩ := (h w t n).1
  exact ⟨L,pos L l,(h v b m).2 L l,fun i => (f i).le⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
