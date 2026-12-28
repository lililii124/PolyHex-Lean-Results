import PatchWeights
import PlacedTables
import WeightsTA
import TileTAFill

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule
open TileCert.TA

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem checkedTA : ∀ t ∈ TA, Checked 16 (passageColor 2) t := by
  have h : TA.all (fun t => decide (Checked 16 (passageColor 2) t)) = true := rfl
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

theorem budgetTA : budget (passageColor 2) TA = 2666 := rfl

theorem placedTA : Placed 16 TA filling (physical coords p0 k) := by
  letI := pointEq
  have h : coords.Nodup := by decide
  exact placed positive h (fun _ => rfl)

theorem fillTA {R : Set X} {v : ℕ → X} {Z : TileRule.Relation}
    {C : TetCover TA.length R} (p : Placed 16 TA C v)
    (lab : ColorChart 16 v (passageColor 2) Z) (w : Weight) :
    ∃ L : HexFilling R (Fin 2666), BoundaryData (ts := TA) C Z w L := by
  rw [← budgetTA]
  exact p.fill checkedTA (solveTA arithmetic) lab w

theorem instanceTA :
    ∃ Z, ColorChart 16 (physical coords p0 k) (passageColor 2) Z ∧
      ∀ w, ∃ L : HexFilling _ (Fin 2666), BoundaryData (ts := TA) filling Z w L := by
  obtain ⟨Z,h⟩ := chart (passageColor 2) placedTA.inj
  exact ⟨Z,h,fillTA placedTA h⟩

end PolyHex.Prescribed.Unnumbered.LocalScheme
