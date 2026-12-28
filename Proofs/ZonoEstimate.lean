import ZonoPanelBound
import ZonoResult

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem sqrt_bound {k m : ℕ} (h : 3 ≤ k) (u : Nat.choose k 2 * 2 ≤ m) :
    k ≤ Nat.sqrt m + 1 := by
  have a : (k - 1) * (k - 1) + (k - 1) = k * (k - 1) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have b : k - 1 ≤ Nat.sqrt m := by
    rw [Nat.le_sqrt]
    rw [Nat.choose_two_right] at u
    omega
  omega

/-- Both counts depend only on the original number of panels. No cardinality
or general position requirement is imposed on a generating list. -/
theorem panel_bound (a : Admissible K B) (s : ∃ n, IsSegmentSum K n) :
    (∃ C h, Mesh K B C ∧ RegularLift K C h ∧
      C.card ≤ Nat.choose (Nat.sqrt B.card + 1) 3 + B.card) ∧
    ∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤
      Nat.choose (Nat.sqrt B.card + 1) 3 + B.card := by
  obtain ⟨n,Z,rfl⟩ := s
  obtain ⟨k,_,W,r,e⟩ := Z.normalize
  rw [← e] at a ⊢
  have m := W.three a.1
  obtain ⟨D,t⟩ := W.ready r a
  rw [← t] at a ⊢
  have l := sqrt_bound m (D.panels a)
  have v := Nat.add_le_add_right (Nat.choose_le_choose 3 l) B.card
  obtain ⟨_,⟨C,h,g,b,u⟩,Q,p,w⟩ := D.solve a
  exact ⟨⟨C,h,g,b,u.trans v⟩,Q,p,w.trans v⟩

end PolyHex.Prescribed.Unnumbered.Lift.Zono
