import LiftCellCount

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {P : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

theorem many_sides (a : Admissible P B) (more : 6 < B.card)
    {Q : Set Y} (q : Almost P Q) : B.card ≤ Nat.card (View.Side P Q) := by
  obtain ⟨D⟩ := View.diagram a q
  obtain ⟨v,j,k⟩ := D.eye
  let s : View.Sight D := ⟨v,j,k⟩
  obtain ⟨_,r⟩ := s.regular
  apply (many_cells a s.mesh r more).trans
  letI := D.sides_finite
  letI := Fintype.ofFinite (View.Side P Q)
  choose f g using fun A : ↥s.cells => (s.lists _).mp A.property
  have inj : Function.Injective f := by
    intro A T e
    exact Subtype.ext ((g A).symm.trans ((congrArg s.region e).trans (g T)))
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem warped_count (m : Mesh Warp.solid Warp.skin C) (r : RegularLift Warp.solid C h) :
    Negative Warp.solid h ∧ 10 ≤ C.card ∧
    ∀ A ∈ C, ∃ x ∈ A.extremePoints ℝ, x ∈ interior Warp.solid := by
  have b := bicuboid_card (B:=Warp.skin) ⟨Warp.v,Warp.list⟩
  have p : 6 < Warp.skin.card := b.symm ▸ (by decide : 6 < 10)
  exact ⟨negative_many warped_admissible m r p,b ▸ many_cells warped_admissible m r p,
    fun _ a => new_corner warped_admissible m r p a⟩

theorem warped_sides {Q : Set Y} (q : Almost Warp.solid Q) :
    10 ≤ Nat.card (View.Side Warp.solid Q) := by
  have b := bicuboid_card (B:=Warp.skin) ⟨Warp.v,Warp.list⟩
  rw [← b]
  exact many_sides warped_admissible (by rw [b]; decide) q

theorem no_lift_without_inner_corner (a : Admissible P B) (m : Mesh P B C)
    (more : 6 < B.card) (A) (inc : A ∈ C) (old : A.extremePoints ℝ ⊆ frontier P) :
    ¬ ∃ c : Coefficients C, VertexSystem B c := by
  intro h
  obtain ⟨_,r⟩ := (vertex_iff m a.1 a.2.1 a.2.2.1).mpr h
  obtain ⟨x,g,i⟩ := new_corner a m r more inc
  exact (old g).2 i

end PolyHex.Prescribed.Unnumbered.Lift
