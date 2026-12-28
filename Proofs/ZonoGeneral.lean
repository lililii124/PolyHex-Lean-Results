import ZonoCodes
import ZonoDirections

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (Z : SumData n) {B : Finset Tuple} {P : Form}

theorem pattern (r : Z.reduced) {c : Fin 4 → Fin n → Bool}
    (h : ∀ L : Form, ∃ u, ∀ j, P (Z.edge j) = 0 → L (Z.edge j) ≠ 0 →
      (c u j = true ↔ 0 < L (Z.edge j))) {i j} (e : i ≠ j)
    (p : P (Z.edge i) = 0) (q : P (Z.edge j) = 0) :
    Function.Bijective (fun u => (c u i,c u j)) := by
  let t (b : Bool) : ℝ := if b then 1 else -1
  have nz (b) : t b ≠ 0 := by cases b <;> simp [t]
  have bit (a b : Bool) (l : a = true ↔ 0 < t b) : a = b := by
    cases a <;> cases b <;> norm_num [t] at l ⊢
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp⟩
  rintro ⟨a,b⟩
  obtain ⟨L,f,g⟩ := Z.pair_form r e (t a) (t b)
  obtain ⟨u,k⟩ := h L
  exact ⟨u,Prod.ext (bit _ _ (by rw [← f]; exact k i p (by rw [f]; exact nz a)))
    (bit _ _ (by rw [← g]; exact k j q (by rw [g]; exact nz b)))⟩

/-- On a supporting plane each pair of different segment directions
would label all four corners bijectively by two signs. With three directions
the two opposite sign vectors leave no room for even one mixed pattern. -/
theorem general (r : Z.reduced) (a : Admissible Z.solid B) (f : Triple n)
    (h : ∀ k, P (Z.edge (f k)) = 0) : P = 0 := by
  by_contra nz
  obtain ⟨c,b⟩ := Z.codes a nz
  obtain ⟨L,l⟩ := Z.all_nonzero r
  obtain ⟨u,p⟩ := b L
  obtain ⟨v,q⟩ := b (-L)
  have opp (i) : c u (f i) ≠ c v (f i) := by
    have w := p _ (h i) (l _)
    have t := q _ (h i) (show (-L) (Z.edge (f i)) ≠ 0 from neg_ne_zero.mpr (l _))
    rw [LinearMap.neg_apply,neg_pos] at t
    intro e
    rw [e,t] at w
    exact (lt_or_gt_of_ne (l (f i))).elim (fun m => lt_asymm m (w.mp m))
      (fun m => lt_asymm m (w.mpr m))
  have ij := Z.pattern r b (f.injective.ne (show (0:Fin 3) ≠ 1 by decide)) (h 0) (h 1)
  have ik := Z.pattern r b (f.injective.ne (show (0:Fin 3) ≠ 2 by decide)) (h 0) (h 2)
  have jk := Z.pattern r b (f.injective.ne (show (1:Fin 3) ≠ 2 by decide)) (h 1) (h 2)
  obtain ⟨s,e⟩ := ij.2 (c u (f 0),c v (f 1))
  have m : c s (f 0) = c u (f 0) := congrArg Prod.fst e
  have t : c s (f 1) = c v (f 1) := congrArg Prod.snd e
  have dich (x y z : Bool) (d : y ≠ z) : x = y ∨ x = z := by
    revert x y z
    decide
  rcases dich (c s (f 2)) _ _ (opp 2) with w|w
  · have eq : s = u := ik.1 (Prod.ext m w)
    exact opp 1 (eq ▸ t)
  have eq : s = v := jk.1 (Prod.ext t w)
  exact opp 0 (eq ▸ m.symm)

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
