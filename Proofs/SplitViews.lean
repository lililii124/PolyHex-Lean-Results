import FacingPlanes
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K D R S T : Set X} {p z : X}

/-- A small part of S joins a ball of viewpoints within K. Separation
from T extends to all of S by moving toward their common point. -/
theorem split_views (ds : Convex ℝ D) (o : IsOpen D) (m : p ∈ D)
    (vr : Convex ℝ R) (u : IsOpen R) (n : z ∈ R)
    (cs : Convex ℝ S) (a : p ∈ S) (ct : Convex ℝ T) (b : p ∈ T)
    (wall : T ⊆ frontier K) (see : ∀ y ∈ S ∩ D, ∀ w ∈ R, segment ℝ y w ⊆ K) :
    ∃ L : X →ₗ[ℝ] ℝ, 0 < L (z-p) ∧ (∀ x ∈ S, L p ≤ L x) ∧ (∀ x ∈ T, L x ≤ L p) := by
  let H := convexHull ℝ ((S ∩ D) ∪ R)
  have sub : H ⊆ K := by
    unfold H
    rw [(cs.inter ds).convexHull_union vr ⟨p,a,m⟩ ⟨z,n⟩]
    intro x h
    obtain ⟨y,t,w,r,s⟩ := mem_convexJoin.mp h
    exact see y t w r s
  have j : z ∈ interior H := interior_maximal
    (show R ⊆ H from subset_union_right.trans (subset_convexHull ℝ _)) u n
  have cv : Convex ℝ H := convex_convexHull _ _
  have dis : Disjoint (interior H) T := disjoint_left.mpr fun _ l t =>
    (wall t).2 (interior_mono sub l)
  obtain ⟨F,c,lo,hi⟩ := geometric_hahn_banach_open cv.interior isOpen_interior ct dis
  have weak : S ∩ D ⊆ {y | F y ≤ c} := by
    intro y hy
    have i : y ∈ H := subset_convexHull ℝ _ (Or.inl hy)
    have h := cv.openSegment_self_interior_subset_interior i j
    have cl := closure_mono h (segment_subset_closure_openSegment (left_mem_segment ℝ y z))
    exact closure_minimal (show interior H ⊆ {y | F y ≤ c} from fun _ k => (lo _ k).le)
      (isClosed_le F.continuous continuous_const) cl
  have e : F p = c := le_antisymm (weak ⟨a,m⟩) (hi _ b)
  refine ⟨-F.toLinearMap,?_,?_,fun x hx => neg_le_neg (e.le.trans (hi x hx))⟩
  · change 0 < -F (z-p)
    rw [map_sub,e]
    exact neg_pos.mpr (sub_neg.mpr (lo z j))
  intro x hx
  apply neg_le_neg
  change F x ≤ F p
  by_contra! h
  obtain ⟨y,t,l⟩ := FacetGeometry.near_point o m x
  have r : F y ≤ c := weak ⟨cs.openSegment_subset a hx l,t⟩
  obtain ⟨α,β,_,pos,s,rfl⟩ := l
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← e] at r
  linarith only [r,mul_lt_mul_of_pos_left h pos,congrArg (fun q => q * F p) s]

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
