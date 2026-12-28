import FacetHeights

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads HexSupport CubeExample
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D U V : ↥C} {f g : X → ℝ}

set_option maxHeartbeats 12000000 in
theorem last_corner : ∀ a b c : Fin 6, axis a ≠ axis b → axis a ≠ axis c → b ≠ c →
    ∀ i j, ¬ On b (cycle a i) → ¬ On c (cycle a i) →
      ¬ On b (cycle a j) → ¬ On c (cycle a j) → i = j := by decide

theorem two_edges (s : Surface K B) (m : Mesh K B C)
    (d : Neighbors U V) (r : Neighbors U A) (t : Neighbors U D)
    (va : V ≠ A) (vd : V ≠ D) (ad : A ≠ D)
    (ha : Triple U V A) (hd : Triple U V D)
    (u : Aff f) (v : Aff g)
    (h : ∀ x ∈ U.val ∩ V.val, x ∈ A.val ∨ x ∈ D.val → f x = g x) :
    ∀ x ∈ U.val ∩ V.val, f x = g x := by
  obtain ⟨p,⟨P⟩,face⟩ := facets m U
  obtain ⟨i,a⟩ := face V d
  obtain ⟨j,b⟩ := face A r
  obtain ⟨k,c⟩ := face D t
  have ij : i ≠ j := by rintro rfl; exact va (different s m d r (a.symm.trans b))
  have ik : i ≠ k := by rintro rfl; exact vd (different s m d t (a.symm.trans c))
  have jk : j ≠ k := by rintro rfl; exact ad (different s m r t (b.symm.trans c))
  have out (l) (e : f (p (cycle i l)) ≠ g (p (cycle i l))) :
      ¬ On j (cycle i l) ∧ ¬ On k (cycle i l) := by
    have mem := a.subset (side_mem p i l)
    exact ⟨fun y => e (h _ mem (Or.inl (b.subset ((P.side_iff _ _).mpr y)).2)),
      fun y => e (h _ mem (Or.inr (c.subset ((P.side_iff _ _).mpr y)).2))⟩
  intro x hx
  refine quad_three (P.quad i) u v ?_ x (a.symm.subset hx)
  intro l w n t'
  exact last_corner i j k ((hit_axis P a b ij).mp ha) ((hit_axis P a c ik).mp hd) jk
    l w (out l n).1 (out l n).2 (out w t').1 (out w t').2

/-- A plane from the left hub to U is rescaled by the value on a
single vertex of the right contact outside the left hub. -/
theorem match_right (s : Surface K B) (m : Mesh K B C) (h : DoubleHub A D)
    (u : Aff f) (z : ∀ x ∈ A.val ∩ D.val, f x = 0)
    (p : ∀ x ∈ D.val, x ∉ A.val → 0 < f x)
    (ua : U ≠ A) (ud : U ≠ D) :
    ∃ l, Aff l ∧ (∀ x ∈ A.val ∩ U.val, l x = 0) ∧
      (∀ x ∈ A.val, x ∉ U.val → l x < 0) ∧ (∀ x ∈ U.val, x ∉ A.val → 0 < l x) ∧
      (∀ x ∈ D.val ∩ U.val, l x = f x) := by
  have du := h.right U ud.symm
  obtain ⟨y,b,n,ext⟩ := edge_extend s m du (h.right A h.ne.symm) ua (by
    obtain ⟨x,i,j,k⟩ := h.cross s m ua ud
    exact ⟨x,j,k,i⟩)
  obtain ⟨l,v,e,c,d⟩ := plane m (h.left U ua.symm)
  let k := f y / l y
  have ly := d y b.2 n
  have kpos : 0 < k := div_pos (p y b.1 n) ly
  refine ⟨_,v.times k,fun x hx => by rw [e x hx,mul_zero],
    fun x hx nx => mul_neg_of_pos_of_neg kpos (c x hx nx),
    fun x hx nx => mul_pos kpos (d x hx nx),ext _ _ (v.times k) u ?_ (div_mul_cancel₀ _ ly.ne')⟩
  intro x hx a
  rw [e x ⟨a,hx.2⟩,z x ⟨a,hx.1⟩,mul_zero]

end PolyHex.Prescribed.Unnumbered.Lift.Across
