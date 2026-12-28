import ShadowGeneric

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

abbrev Bit := ZMod 2

theorem twice (u : Bit) : u + u = 0 := by
  have two : (2 : Bit) = 0 := by decide
  rw [← two_mul,two,zero_mul]

theorem zero_pair {u v : Bit} : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (twice v).symm)
  · rintro rfl
    exact twice _

theorem opposite_pair {u v : Bit} : u + v = 1 ↔ u ≠ v := by
  exact (by decide : ∀ a b : ZMod 2, a + b = 1 ↔ a ≠ b) u v

open scoped Classical in
noncomputable def bit (P : Prop) : Bit := if P then 1 else 0

theorem bit_of {P : Prop} (h : P) : bit P = 1 := if_pos h
theorem bit_not {P : Prop} (h : ¬ P) : bit P = 0 := if_neg h

theorem bit_eq {P R : Prop} : bit P = bit R ↔ (P ↔ R) := by
  by_cases h : P
  · rw [bit_of h,iff_true_intro h,true_iff]
    by_cases k : R
    · exact iff_of_true (bit_of k).symm k
    · rw [bit_not k]
      exact iff_of_false one_ne_zero k
  rw [bit_not h,iff_false_intro h,false_iff]
  by_cases k : R
  · rw [bit_of k]
    exact iff_of_false zero_ne_one (not_not.mpr k)
  exact iff_of_true (bit_not k).symm k

theorem sides_cancel (Q : Grid K F q) (u : Fin q → Bit) :
    ∑ f, ∑ j, u (Q.face_edge f j) = 0 := by
  classical
  let w := fun (e : Fin q) f j => if Q.face_edge f j = e then u e else 0
  have part (f j) : u (Q.face_edge f j) = ∑ e, w e f j := by
    simp [w]
  simp_rw [part]
  have flip (f) : ∑ j, ∑ e, w e f j = ∑ e, ∑ j, w e f j := Finset.sum_comm
  simp_rw [flip]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨a,b,n,r⟩ := Q.twice e
  have row (f) : ∑ j, w e f j =
      (if f = a then u e else 0) + (if f = b then u e else 0) := by
    by_cases h : ∃ j, Q.face_edge f j = e
    · have one : ∑ j, w e f j = u e := by
        obtain ⟨j,m⟩ := h
        rw [Finset.sum_eq_single j]
        · exact if_pos m
        · intro i _ ne
          exact if_neg (fun t => ne (Q.distinct f (t.trans m.symm)))
        · simp
      rw [one]
      rcases (r f).mp h with rfl|rfl
      · simp [n]
      · simp [n.symm]
    have no := mt (r f).mpr h
    push_neg at no
    rw [if_neg no.1,if_neg no.2,add_zero]
    exact Finset.sum_eq_zero fun j _ => if_neg (fun k => h ⟨j,k⟩)
  simp_rw [row]
  rw [Finset.sum_add_distrib]
  simpa using twice (u e)

end PolyHex.Prescribed.Unnumbered.PL.Winding
