import SchlegelProjection

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}

theorem from_almost (a : Admissible P B) (q : Almost P Q) :
    ∃ C h, Mesh P B C ∧ RegularLift P C h := by
  obtain ⟨D⟩ := View.diagram a q
  obtain ⟨v,c,n⟩ := D.eye
  let s : View.Sight D := ⟨v,c,n⟩
  obtain ⟨h,r⟩ := s.regular
  exact ⟨_,h,s.mesh,r⟩

/-- The input set and the prescribed boundary are unchanged. -/
theorem schlegel_iff (a : Admissible P B) :
    (∃ C h, Mesh P B C ∧ RegularLift P C h) ↔ ∃ T, Almost P T :=
  ⟨fun ⟨_,_,m,r⟩ => from_regular a m r,fun ⟨_,q⟩ => from_almost a q⟩

theorem three_of_four (f : FourTarget) : SchlegelTarget :=
  fun P B a => (schlegel_iff a).mpr (f P B a)

theorem targets_iff : SchlegelTarget ↔ FourTarget :=
  ⟨four_of_three,three_of_four⟩

end PolyHex.Prescribed.Unnumbered.Lift
