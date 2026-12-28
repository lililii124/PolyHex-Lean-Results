import CompactBands
import CompactRemainders
import BandRoute
import CompactQuality
import ReferenceWeights

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical MirrorBand SJ
open SJ.ChartFamily (BoundedBand)
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q}
variable (A : ChartFamily Turns.roof) (B : ChartFamily (Tet TetPassage.v)) (T : Set FourNodes)

structure Conditioned (z : Zoom) (D : p.Charts) : Prop where
  turns : ∀ i b, A.Contains z (ramp D i b).toLinearMap
  tubes : ∀ i b, B.Contains z (path D i b).toLinearMap
  ordinary : ∀ i b, z.apply ∘ p.plain i b ∈ T

theorem bound_bands :
    ∃ S W, Shapes S ∧ Scalars W ∧
      ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts) (z : Zoom),
      Conditioned A B T z D →
      (∀ a, Within S z (Station.fixed (line D a))) ∧
      Capped W (Installed.referenceWeight (line D)) := by
  have tube : hull (Aperture.corner (TetPassage.entry false))
      (Aperture.corner (TetPassage.exit false)) ⊆ Tet TetPassage.v := by
    rw [tet_hull]
    exact TetPassage.subset false
  have turn (j : Fin 4) : hull (Turns.layer false j.castSucc)
      (Turns.layer false j.succ) ⊆ Turns.roof := by
    rw [turn_hull]
    exact Turns.band_sub false j
  obtain ⟨U,V,cu,cv,t⟩ := B.column (tetData false) tube
  choose R Y r y m using fun j => A.column (turnData false j) (turn j)
  let S := U ∪ ⋃ j, R j
  let W := ({1} : Set ℝ) ∪ (V ∪ ⋃ j, Y j)
  have cs : Shapes S := cu.union ⟨isCompact_iUnion (fun j => (r j).1),by
    intro x h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact (r j).2 x hj⟩
  have cw : Scalars W := Scalars.one.union (cv.union ⟨isCompact_iUnion (fun j => (y j).1),by
    intro x h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact (y j).2 x hj⟩)
  have o : (1:ℝ) ∈ W := Or.inl rfl
  refine ⟨S,W,cs,cw,?_⟩
  intro K F q Q p D z h
  have all (a : BandId F) : BoundedBand S W z (line D a).Y := by
    rcases a with ⟨i,b,(_|j)⟩
    · have l := t z _ (tube_pos (path_pos D i b)) (h.tubes i b)
      exact ⟨fun k => Or.inl (l.1 k),fun x hx => Or.inr (Or.inl (l.2 x hx))⟩
    · have l := m j z _ (step_pos (ramp_pos D i b) j) (h.turns i b)
      exact ⟨fun k => Or.inr (mem_iUnion.mpr ⟨j,l.1 k⟩),
        fun x hx => Or.inr (Or.inr (mem_iUnion.mpr ⟨j,l.2 x hx⟩))⟩
  exact ⟨fun a => (ChartFamily.of_band (B:=line D a) (all a) o).1,
    Installed.reference_capped _ o (fun a => (ChartFamily.of_band (B:=line D a) (all a) o).2)⟩

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
