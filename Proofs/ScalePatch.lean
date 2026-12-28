import ReflexRays
import InwardCone

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
open Cone (ray)
variable {K U : Set X} {A : Set (X →ₗ[ℝ] ℝ)} {p w : X}

/-- A positive dilation along a segment in the patch does not change
membership. Approximating the source by points off all the planes
also covers directions lying in one or several planes. -/
theorem dilate (d : Domain K) (h : Patch K U p A)
    {x : X} (hx : x ∈ K) {c : ℝ} (pos : 0 < c)
    (seg : segment ℝ x (ray p (x-p) c) ⊆ U) : ray p (x-p) c ∈ K := by
  let f := fun y : X => ray p (y-p) c
  have cont : Continuous f := continuous_const.add
    ((continuous_id.sub continuous_const).const_smul _)
  by_contra no
  let W := {y | segment ℝ y (f y) ⊆ U} ∩ f ⁻¹' Kᶜ
  have op : IsOpen W := (tube continuous_id cont h.1).inter
    (d.compact.isClosed.isOpen_compl.preimage cont)
  have near : (W ∩ interior K).Nonempty :=
    Nonempty.of_closure ⟨x,op.inter_closure ⟨⟨seg,no⟩,d.solid.symm.subset hx⟩⟩
  obtain ⟨z,m,⟨leg,out⟩,ins⟩ := (Visibility.avoid_planes A h.2.1 h.2.2.1 p).exists_mem_open
    (op.inter isOpen_interior) near
  have ok : segment ℝ z (f z) ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases b : y ∈ K
    · left
      by_contra n
      obtain ⟨L,a,e⟩ := h.2.2.2 y ⟨leg hy,subset_closure b,n⟩
      apply m L a
      obtain ⟨r,s,hr,hs,t,rfl⟩ := hy
      have k : 0 < r+s*c := by
        rcases hs.eq_or_lt with u|u
        · rw [← u,zero_mul,add_zero]
          linarith
        exact add_pos_of_nonneg_of_pos hr (mul_pos u pos)
      simp only [f,ray,map_add,map_smul,smul_eq_mul,map_sub] at e
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ k.ne'
      rw [mul_zero]
      linarith only [e,congrArg (fun r => r * L p) t]
    exact Or.inr b
  have all := (convex_segment (𝕜:=ℝ) z (f z)).isPreconnected.subset_left_of_subset_union
    isOpen_interior d.compact.isClosed.isOpen_compl
    (disjoint_left.mpr (fun _ i n => n (interior_subset i))) ok ⟨z,left_mem_segment _ _ _,ins⟩
  exact out (interior_subset (all (right_mem_segment _ _ _)))

theorem outside_prefix (d : Domain K) (h : Patch K U p A)
    {c : ℝ} (pos : 0 < c) (seg : segment ℝ p (ray p (p-w) c) ⊆ U)
    (out : ray p (p-w) c ∉ K) : Beyond K p w := by
  refine ⟨c,pos,?_⟩
  intro t ht hit
  have mem : ray p (p-w) t ∈ segment ℝ p (ray p (p-w) c) := by
    rw [segment_eq_image']
    refine ⟨t/c,⟨(div_pos ht.1 pos).le,(div_lt_one pos).mpr ht.2 |>.le⟩,?_⟩
    change p + (t/c) • (ray p (p-w) c - p) = ray p (p-w) t
    rw [ray,ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ pos.ne']
  have eq : ray p (ray p (p-w) t - p) (c/t) = ray p (p-w) c := by
    rw [ray,ray,ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.1.ne']
  apply out
  rw [← eq]
  apply dilate d h hit (div_pos pos ht.1)
  rw [eq]
  exact ((convex_segment _ _).segment_subset mem (right_mem_segment _ _ _)).trans seg

end PolyHex.Prescribed.Unnumbered.Unbent
