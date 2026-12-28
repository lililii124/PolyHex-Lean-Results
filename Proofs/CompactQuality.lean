import ScaleQuality

namespace PolyHex.Prescribed.Unnumbered.SJ
open Cubical Set HexSupport CubeExample

namespace Shapes

theorem columns (i : Fin 3) :
    Continuous (fun a : Nodes × X => column a.1 a.2 i) := by
  apply continuous_pi
  intro j
  simp only [column, Pi.sub_apply, trilinear, blend, Function.update]
  split_ifs <;> fun_prop

theorem jac_cont : Continuous (fun a : Nodes × X => jac a.1 a.2) :=
  Sign.cont_det (columns 0) (columns 1) (columns 2)

theorem origin_cont : Continuous (fun p : Nodes => jac p 0) :=
  jac_cont.comp (continuous_id.prod_mk continuous_const)

theorem den_cont : Continuous (fun a : Nodes × X => denom a.1 a.2) := by
  have e (i) : Continuous (fun a : Nodes × X => len (column a.1 a.2 i)) := by
    have h (j) := (continuous_apply j).comp (columns i)
    simp only [Function.comp_def] at h
    unfold len
    fun_prop
  exact ((e 0).mul (e 1)).mul (e 2)

variable {S T : Set Nodes}
theorem union (s : Shapes S) (t : Shapes T) : Shapes (S ∪ T) := by
  exact ⟨s.1.union t.1, fun p h => h.elim (s.2 p) (t.2 p)⟩

theorem swap (s : Shapes S) :
    Shapes ((fun p : Nodes => p ∘ Sign.swap) '' S) := by
  have c : Continuous (fun p : Nodes => p ∘ Sign.swap) :=
    continuous_pi fun i => continuous_apply (Sign.swap i)
  refine ⟨s.1.image c,?_⟩
  rintro _ ⟨p,h,rfl⟩
  obtain ⟨a,rfl⟩ := s.2 _ h
  obtain ⟨P⟩ := a.exists_planes
  exact ⟨(Sign.swap_planes P).cell,rfl⟩

set_option maxHeartbeats 800000 in
theorem positive_min (s : Shapes S) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, Oriented p → ∀ x ∈ cube, r ≤ scaled p x := by
  let T := (S ∩ {p | 0 ≤ jac p 0}) ×ˢ cube
  have co : IsCompact T :=
    (s.1.inter_right (isClosed_le continuous_const origin_cont)).prod
      CubeExample.domain.compact
  have pos (a : Nodes × X) (ha : a ∈ T) : 0 < jac a.1 a.2 ∧ 0 < denom a.1 a.2 := by
    obtain ⟨c,e⟩ := s.2 _ ha.1.1
    obtain ⟨P⟩ := c.exists_planes
    rw [e] at P
    have nz := Sign.nonsingular P (show (0 : X) ∈ cube from left_mem_Icc.mpr zero_le_one)
    have o : Oriented a.1 := lt_of_le_of_ne ha.1.2 nz.symm
    obtain ⟨u,h⟩ := Sign.positive P o ha.2
    exact ⟨u,mul_pos (mul_pos (h 0) (h 1)) (h 2)⟩
  by_cases ne : T.Nonempty
  · have cont : ContinuousOn (fun a : Nodes × X => scaled a.1 a.2) T :=
      jac_cont.continuousOn.div den_cont.continuousOn (fun a ha => (pos a ha).2.ne')
    obtain ⟨a,h,m⟩ := co.exists_isMinOn ne cont
    exact ⟨scaled a.1 a.2,div_pos (pos a h).1 (pos a h).2,fun p hp o x hx =>
      m (show (p,x) ∈ T from ⟨⟨hp,le_of_lt o⟩,hx⟩)⟩
  · exact ⟨1,one_pos,fun p hp o x hx => False.elim (ne ⟨(p,x),⟨hp,le_of_lt o⟩,hx⟩)⟩

theorem cell (s : Shapes S) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : Zoom) (c : HexCell), z.nodes c.corner ∈ S →
      CellQuality r c.body := by
  obtain ⟨r,pr,lower⟩ := (s.union s.swap).positive_min
  refine ⟨r,pr,fun z c hc => ?_⟩
  let U := S ∪ (fun p : Nodes => p ∘ Sign.swap) '' S
  have transport (a : HexCell) (eq : a.body = c.body) (o : Oriented a.corner)
      (inU : z.nodes a.corner ∈ U) : CellQuality r c.body :=
    ⟨a,eq,o,fun x hx => (lower _ inU ((z.orientation _).mpr o) x hx).trans_eq
      (z.quality a.corner x)⟩
  obtain ⟨P⟩ := c.exists_planes
  rcases lt_or_gt_of_ne (Sign.nonsingular P (show (0:X) ∈ cube from left_mem_Icc.mpr zero_le_one)) with neg|pos
  · refine transport (Sign.swap_planes P).cell ?_ ?_ (Or.inr ⟨_,hc,rfl⟩)
    · rw [c.hull]
      change convexHull ℝ (range (c.corner ∘ Sign.swap)) = convexHull ℝ (range c.corner)
      rw [range_comp,show range Sign.swap = univ from range_eq_univ.mpr
        (fun u => ⟨Sign.swap u,rfl⟩),image_univ]
    · change 0 < jac (c.corner ∘ Sign.swap) 0
      rw [Sign.origin]
      rw [Sign.origin] at neg
      change 0 < det (c.corner (Sign.nextBit 1)-c.corner Sign.base)
        (c.corner (Sign.nextBit 0)-c.corner Sign.base) (c.corner (Sign.nextBit 2)-c.corner Sign.base)
      unfold det at neg ⊢
      linarith
  · exact transport c rfl pos (Or.inl hc)

theorem bound (s : Shapes S) :
    ∃ r : ℝ, 0 < r ∧ ∀ C, (∃ z, Controlled S z C) → Good C r := by
  obtain ⟨r,pr,h⟩ := s.cell
  refine ⟨r,pr,?_⟩
  rintro C ⟨z,control⟩ A hA
  obtain ⟨c,rfl,hc⟩ := control A hA
  exact h z c hc
end Shapes

theorem from_shapes (h : RegularShapes) : RegularTarget := by
  intro η pos small
  obtain ⟨S,s,b,f⟩ := h η pos small
  obtain ⟨r,hr,g⟩ := s.bound
  refine ⟨r,hr,b,fun K B a => ?_⟩
  obtain ⟨C,m,n,t⟩ := f K B a
  exact ⟨C,m,n,g C t⟩

end PolyHex.Prescribed.Unnumbered.SJ
