import ZonoNormalize
import ZonoAxes
import ZonoRegular

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {n : ℕ}

/-- The only extra geometric condition is equality to a sum of n segments.
The given boundary is kept with its original coordinates and panels.
Repeated, zero and parallel generators are allowed. -/
theorem segment_sum (a : Admissible K B) (s : IsSegmentSum K n) :
    (∃ k, 3 ≤ k ∧ k ≤ n ∧ ∃ C h, Mesh K B C ∧ Coherent K C h ∧ C.card = Nat.choose k 3) ∧
    (∃ C h, Mesh K B C ∧ RegularLift K C h ∧ C.card ≤ Nat.choose n 3 + B.card) ∧
    ∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤ Nat.choose n 3 + B.card := by
  obtain ⟨Z,rfl⟩ := s
  obtain ⟨k,l,W,r,e⟩ := Z.normalize
  rw [← e] at a ⊢
  have m := W.three a.1
  obtain ⟨D,t⟩ := W.ready r a
  rw [← t] at a ⊢
  obtain ⟨b,⟨C,h,g,v,c⟩,Q,u,d⟩ := D.solve a
  have x := Nat.add_le_add_right (Nat.choose_le_choose 3 l) B.card
  exact ⟨⟨k,m,l,b⟩,⟨C,h,g,v,c.trans x⟩,Q,u,d.trans x⟩

end PolyHex.Prescribed.Unnumbered.Lift.Zono
