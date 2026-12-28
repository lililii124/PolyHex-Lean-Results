import BeltPair
import TreeLift
import WarpedNecessary

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

/-- A geometric hypothesis only. The mesh and the lifting coefficients are outputs.
    The ten panels must be the ten actual facets. -/
theorem planar_bicuboid (a : Admissible K B) (v : RingVertex → X) (p : PanelList B v)
    (dep : ¬ AffineIndependent ℝ (fun j : Fin 4 => v (1,j))) :
    (∃ C, Mesh K B C ∧ C.card = 2) ∧
    (∃ T h, Mesh K B T ∧ RegularLift K T h ∧ 10 ≤ T.card ∧ T.card ≤ 12) ∧
    (∃ Q, Almost K Q ∧ 10 ≤ Nat.card (View.Side K Q) ∧ Nat.card (View.Side K Q) ≤ 12) := by
  have n := bicuboid_card (B:=B) ⟨v,p⟩
  have many : 6 < B.card := by omega
  obtain ⟨inj,r,faces⟩ := p
  let D : Belt.Layout K B := ⟨a,v,r,inj,faces⟩
  obtain ⟨C,m,c⟩ := D.pair dep
  obtain ⟨⟨T,h,g,l,t⟩,⟨Q,q,z⟩⟩ := Across.solve_two a m c.le
  have low := many_cells a g l many
  have qlow := many_sides a many q
  exact ⟨⟨C,m,c⟩,⟨T,h,g,l,by omega,by omega⟩,⟨Q,q,by omega,by omega⟩⟩

theorem bicuboid_alternative (a : Admissible K B) (p : Bicuboid B) :
    WarpedBicuboid B ∨ ((∃ T h, Mesh K B T ∧ RegularLift K T h ∧ 10 ≤ T.card ∧ T.card ≤ 12) ∧
      (∃ Q, Almost K Q ∧ 10 ≤ Nat.card (View.Side K Q) ∧ Nat.card (View.Side K Q) ≤ 12)) := by
  obtain ⟨v,f⟩ := p
  by_cases w : AffineIndependent ℝ (fun j : Fin 4 => v (1,j))
  · exact Or.inl ⟨v,f,w⟩
  exact Or.inr (planar_bicuboid a v f w).2

/-- The distinction between the two boundary conditions is real when the
    mesh is held fixed. -/
theorem planar_two_free_only (a : Admissible K B) (v : RingVertex → X) (p : PanelList B v)
    (dep : ¬ AffineIndependent ℝ (fun j : Fin 4 => v (1,j))) :
    ∃ C, Mesh K B C ∧ C.card = 2 ∧ (∃ h, Coherent K C h) ∧ ¬ ∃ h, RegularLift K C h := by
  obtain ⟨C,m,n⟩ := (planar_bicuboid a v p dep).1
  refine ⟨C,m,n,Across.forest_coherent a.1 a.2.2.1 m (Across.forest_two n.le),?_⟩
  rintro ⟨h,r⟩
  have ten := bicuboid_card (B:=B) ⟨v,p⟩
  have lower := many_cells a m r (by omega)
  omega

end PolyHex.Prescribed.Unnumbered.Lift
