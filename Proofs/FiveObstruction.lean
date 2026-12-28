import CliqueContacts
import WarpedLower

namespace PolyHex.Prescribed.Unnumbered.Incidences
open Set Cubical BoundaryQuads Pairing
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {F q H : ℕ} {Q : Grid K F q} (G : Geometric Q H)

open HexSupport CubeExample

/-- Five cells cannot be pairwise facet neighbours. -/
theorem not_five (M : Geometric Q 5) : ¬ Complete M := by
  intro full
  have diff (j : Fin 4) : (0:Fin 5) ≠ j.succ := (Fin.succ_ne_zero j).symm
  choose f eq using fun j : Fin 4 =>
    ((M.mesh.cell 0).facet_iff _).mp (full 0 j.succ (diff j))
  have inj : Function.Injective (fun j => axis (f j)) := by
    intro j k e
    by_contra ne
    have n : j.succ ≠ k.succ := fun u => ne (Fin.succ_injective _ u)
    obtain ⟨l,t,r,s⟩ := (by decide : ∀ i j k : Fin 5, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l)
      0 j.succ k.succ
    have hit := triple M full (diff j) (diff k) t n r s
    have sep := different_faces M (eq j) (eq k) (diff j) (diff k) n
    exact (axis_hit M (eq j) (eq k) sep).mp hit e
  have impossible := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at impossible
  omega

theorem strict_five (s : Surface K B) (m : Mesh K B C) (h : C.card = 5) :
    10 < B.card := by
  have n := capacity s m
  rw [h] at n
  obtain ⟨q,T,b⟩ := s.grid
  obtain ⟨L,_⟩ := b.index m
  obtain ⟨M,_⟩ := L.geometric
  rw [h] at M
  by_contra bad
  exact not_five M (complete_of_tight M (by omega))

theorem bicuboid_gap (s : Surface K B) (p : Bicuboid B) (m : Mesh K B C) :
    C.card ≤ 2 ∨ 6 ≤ C.card := by
  have size := gap s p m
  have ten := bicuboid_card p
  have out : C.card ≠ 5 := fun h => (strict_five s m h).ne ten.symm
  omega

theorem warped_six (s : Surface K B) (p : WarpedBicuboid B) (m : Mesh K B C) :
    6 ≤ C.card := by
  have lower := warped_lower s p m
  obtain ⟨v,b,_⟩ := p
  have g := bicuboid_gap s ⟨v,b⟩ m
  omega

theorem sample_six (m : Mesh Warp.solid Warp.skin C) : 6 ≤ C.card :=
  warped_six Warp.surface Warp.warped m

end PolyHex.Prescribed.Unnumbered.Incidences
