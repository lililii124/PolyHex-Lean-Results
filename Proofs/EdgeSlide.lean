import OrthogonalSlide

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}
open Aperture

theorem slide {x y : X} (d : Domain K) (n : x ≠ y)
    (h : p ∈ segment ℝ x y) {A : Set (X →ₗ[ℝ] ℝ)} (a : Patch K U p A)
    (axis : ∀ L ∈ A, L y = L x)
    (strip : segment ℝ p ((1/2:ℝ) • (x+y)) ⊆ U)
    {r} (pos : 0 < r) (cv : Convex ℝ (crossSection K x y r)) : Local K p := by
  let m := (1/2:ℝ) • (x+y)
  let f := toPlane (normal x y) (y-x) m
  have mid : f p = m := at_midpoint n h
  have cont : Continuous f := toPlane_cont _ _ _
  have op : IsOpen ({z | segment ℝ z (f z) ⊆ U} ∩ f ⁻¹' Metric.ball m r) :=
    (tube continuous_id cont a.1).inter (Metric.isOpen_ball.preimage cont)
  have near : segment ℝ p (f p) ⊆ U ∧ f p ∈ Metric.ball m r := by
    rw [mid]
    exact ⟨strip,Metric.mem_ball_self pos⟩
  obtain ⟨s,sp,small⟩ := Metric.isOpen_iff.mp op p near
  have move (z) (hz : z ∈ Metric.ball p s) :
      z ∈ K ↔ f z ∈ crossSection K x y r := by
    have eq (L) (hl : L ∈ A) : L z = L (f z) := by
      unfold f toPlane
      rw [map_add,map_smul,map_sub L y x,axis L hl,sub_self,smul_zero,add_zero]
    rw [same d a eq (small hz).1]
    exact ⟨fun t => ⟨t,(small hz).2,(plane_iff x y _ _).mpr
      (level _ _ _ (nonzero n) z)⟩,fun t => t.1⟩
  refine ⟨s,sp,?_⟩
  intro u hu v hv l t b c e
  have w := (show Convex ℝ (Metric.ball p s) from convex_ball _ _) hu.2 hv.2 b c e
  refine ⟨(move _ w).mpr ?_,w⟩
  unfold f
  rw [toPlane_mix _ _ _ _ _ _ _ e]
  exact cv ((move u hu.2).mp hu.1) ((move v hv.2).mp hv.1) b c e

theorem edge_slide {x y : X} (d : Domain K) (orig : Edge B {x,y}) (n : x ≠ y)
    (zero : reflexCount K B = 0) (h : p ∈ segment ℝ x y)
    {A : Set (X →ₗ[ℝ] ℝ)} (a : Patch K U p A)
    (axis : ∀ L ∈ A, L y = L x)
    (strip : segment ℝ p ((1/2:ℝ) • (x+y)) ⊆ U) : Local K p := by
  classical
  have good : ∃ r, 0 < r ∧ Convex ℝ (crossSection K x y r) := by
    by_contra! fail
    have bad : Reflex K {x,y} := ⟨x,y,n,rfl,1,one_pos,fun s b _ => fail s b⟩
    unfold reflexCount at zero
    have m := Finset.mem_filter.mpr ⟨(raw_edges_iff B _).mpr orig,bad⟩
    exact (Finset.card_pos.mpr ⟨_,m⟩).ne' zero
  obtain ⟨r,pos,cv⟩ := good
  exact slide d n h a axis strip pos cv

end PolyHex.Prescribed.Unnumbered.Unbent
