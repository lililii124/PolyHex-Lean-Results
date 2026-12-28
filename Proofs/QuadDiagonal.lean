import QuadFrame

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X}

/-- One of the two diagonals has the other rays strictly on opposite sides
of its plane, provided the rays span three dimensions. -/
theorem RingAt.diagonal (r : RingAt B p a b c d) (s : Surface K B) (g : Frame p a b c) :
    Across p a b c d ∨ Across p b c d a := by
  obtain ⟨x,y,z,e⟩ := g.resolve d
  by_cases h : y < 0
  · left
    obtain ⟨L,i,j,k⟩ := g 0 1 0
    refine ⟨⟨L,i,k,zero_lt_one.trans_eq j.symm,?_⟩,?_⟩
    · simpa only [e,map_add,map_smul,smul_eq_mul,i,j,k,mul_one,mul_zero,
        zero_add,add_zero] using h
    intro u v
    obtain ⟨M,f,_,l⟩ := g u 0 v
    exact ⟨M,f,l⟩
  have hy := le_of_not_gt h
  have a1 : ¬(0 ≤ x ∧ z ≤ 0) := by
    rintro ⟨hx,hz⟩
    apply no_cross s r.ab r.cd r.ad r.bd hx hy (neg_nonneg.mpr hz)
    rw [e,neg_smul,add_neg_cancel_right]
  have a2 : ¬(x ≤ 0 ∧ 0 ≤ z) := by
    rintro ⟨hx,hz⟩
    apply no_cross s r.cb r.ad r.cd r.bd hz hy (neg_nonneg.mpr hx)
    rw [e,neg_smul]
    abel
  have sign : (0 < x ∧ 0 < z) ∨ (x < 0 ∧ z < 0) := by
    rcases le_total 0 x with l|l
    · have o := lt_of_not_ge (fun m => a1 ⟨l,m⟩)
      exact Or.inl ⟨lt_of_not_ge (fun m => a2 ⟨m,o.le⟩),o⟩
    have o := lt_of_not_ge (fun m => a2 ⟨l,m⟩)
    exact Or.inr ⟨lt_of_not_ge (fun m => a1 ⟨m,o.le⟩),o⟩
  have pos : 0 < x/z := sign.elim (fun t => div_pos t.1 t.2)
    (fun t => div_pos_of_neg_of_neg t.1 t.2)
  have nz := ne_of_gt pos
  have x0 : x ≠ 0 := fun v => nz (by rw [v,zero_div])
  have z0 : z ≠ 0 := fun v => nz (by rw [v,div_zero])
  obtain ⟨L,i,j,k⟩ := g (-1) 0 (x/z)
  right
  refine ⟨⟨L,j,?_,pos.trans_eq k.symm,by rw [i]; norm_num⟩,?_⟩
  · rw [e,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      i,j,k,show z * (x / z) = x by rw [mul_comm,div_mul_cancel₀ _ z0]]
    ring
  intro u v
  obtain ⟨M,o,t,l⟩ := g ((v-y*u)/x) u 0
  refine ⟨M,t,?_⟩
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    o,t,l,show x * ((v-y*u)/x) = v-y*u by rw [mul_comm,div_mul_cancel₀ _ x0]]
  ring

theorem RingAt.mirror (r : RingAt B p a b c d) : RingAt B p b a d c := by
  refine ⟨?_,r.bd,r.ac,r.avoid,r.skip,r.ab.swap,r.ad.swap,r.cd.swap,r.cb.swap⟩
  intro y t
  rcases r.cover y t with e|e|e|e
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inr e))
  exact Or.inr (Or.inr (Or.inl e))

theorem RingAt.choose (r : RingAt B p a b c d) (s : Surface K B) (nf : ¬ FlatFan B p) :
    ∃ u v w x, RingAt B p u v w x ∧ Across p u v w x := by
  obtain ⟨_,q,m,i,j⟩ := r.ab
  obtain ⟨L,n,h⟩ := (s.strict _ m).1
  have vals {x} (b : Spoke q p x) : L (x-p) = 0 := by
    obtain ⟨k,rfl,e⟩ := b.location
    rw [map_sub,h]
    rcases e with rfl|rfl <;> rw [h,sub_self]
  by_cases y : L (c-p) = 0
  · by_cases z : L (d-p) = 0
    · exfalso
      apply nf
      refine ⟨L,n,?_⟩
      intro u k
      apply sub_eq_zero.mp
      rw [← map_sub]
      rcases r.cover _ k with rfl|rfl|rfl|rfl
      · exact vals i
      · exact vals j
      · exact y
      exact z
    rcases r.mirror.diagonal s (frame r.ab.swap s L (vals j) (vals i) z) with t|t
    · exact ⟨_,_,_,_,r.mirror,t⟩
    exact ⟨_,_,_,_,r.mirror.turn,t⟩
  rcases r.diagonal s (frame r.ab s L (vals i) (vals j) y) with t|t
  · exact ⟨_,_,_,_,r,t⟩
  exact ⟨_,_,_,_,r.turn,t⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
