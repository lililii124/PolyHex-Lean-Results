import CoherentShell

namespace PolyHex.Prescribed.Unnumbered.Lift.Coherent
open Set Cubical BoundaryQuads Filter Topology
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

/-- A free-boundary coherent mesh can be replaced by a boundary-level mesh.
    Each projected cell comes either from an old cell or from a boundary panel. -/
theorem level (a : Admissible K B) (m : Mesh K B C) (r : Coherent K C h) :
    ∃ C' g, Mesh K B C' ∧ RegularLift K C' g ∧ C'.card ≤ C.card + B.card := by
  classical
  obtain ⟨f,t,n⟩ := lower a.1 r
  obtain ⟨D⟩ := View.diagram a (solid m t n a)
  obtain ⟨v,u,k⟩ := D.eye
  let s : View.Sight D := ⟨v,u,k⟩
  obtain ⟨g,p⟩ := s.regular
  refine ⟨_,g,s.mesh,p,?_⟩
  choose side eq using fun A : ↥s.cells => (s.lists _).mp A.property
  choose lab matchLab using fun A : ↥s.cells => listed m t n a (side A)
  have inj : Function.Injective lab := by
    intro A T e
    have sides : side A = side T := Subtype.ext
      ((matchLab A).trans ((congrArg (panel f) e).trans (matchLab T).symm))
    exact Subtype.ext ((eq A).symm.trans ((congrArg s.region sides).trans (eq T)))
  simpa only [Label,Fintype.card_sum,Fintype.card_coe] using Fintype.card_le_of_injective lab inj

theorem side_bound (a : Admissible K B) (m : Mesh K B C) (r : Coherent K C h) :
    ∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤ C.card + B.card := by
  classical
  obtain ⟨f,t,n⟩ := lower a.1 r
  have poly := solid m t n a
  refine ⟨_,poly,?_⟩
  obtain ⟨D⟩ := View.diagram a poly
  letI := D.sides_finite
  letI := Fintype.ofFinite (View.Side K (slab K f))
  choose lab eq using listed m t n a
  have inj : Function.Injective lab := by
    intro A T e
    exact Subtype.ext ((eq A).trans ((congrArg (panel f) e).trans (eq T).symm))
  rw [Nat.card_eq_fintype_card]
  simpa only [Label,Fintype.card_sum,Fintype.card_coe] using Fintype.card_le_of_injective lab inj

end PolyHex.Prescribed.Unnumbered.Lift.Coherent

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical
variable {K : Set X} {B : Finset Tuple}

theorem coherent_iff (a : Admissible K B) :
    (∃ C h, Mesh K B C ∧ RegularLift K C h) ↔ ∃ C h, Mesh K B C ∧ Coherent K C h := by
  refine ⟨fun ⟨C,h,m,r⟩ => ⟨C,h,m,r.coherent⟩,?_⟩
  rintro ⟨_,_,m,r⟩
  obtain ⟨C,g,n,s,_⟩ := Coherent.level a m r
  exact ⟨C,g,n,s⟩

theorem almost_iff_coherent (a : Admissible K B) :
    (∃ Q, Almost K Q) ↔ ∃ C h, Mesh K B C ∧ Coherent K C h :=
  (schlegel_iff a).symm.trans (coherent_iff a)

end PolyHex.Prescribed.Unnumbered.Lift
