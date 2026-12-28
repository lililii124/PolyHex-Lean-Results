import PatchWeights
import PlacedTables
import WeightsTB
import TileTBFill

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule
open TileCert.TB

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem checkedTB : ∀ t ∈ TB, Checked 16 (passageColor 3) t := by
  have h : TB.all (fun t => decide (Checked 16 (passageColor 3) t)) = true := rfl
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

theorem budgetTB : budget (passageColor 3) TB = 2666 := rfl

theorem placedTB : Placed 16 TB filling (physical coords p0 k) := by
  letI := pointEq
  have h : coords.Nodup := by decide
  exact placed positive h (fun _ => rfl)

theorem fillTB {R : Set X} {v : ℕ → X} {Z : TileRule.Relation}
    {C : TetCover TB.length R} (p : Placed 16 TB C v)
    (lab : ColorChart 16 v (passageColor 3) Z) (w : Weight) :
    ∃ L : HexFilling R (Fin 2666), BoundaryData (ts := TB) C Z w L := by
  rw [← budgetTB]
  exact p.fill checkedTB (solveTB arithmetic) lab w

theorem instanceTB :
    ∃ Z, ColorChart 16 (physical coords p0 k) (passageColor 3) Z ∧
      ∀ w, ∃ L : HexFilling _ (Fin 2666), BoundaryData (ts := TB) filling Z w L := by
  obtain ⟨Z,h⟩ := chart (passageColor 3) placedTB.inj
  exact ⟨Z,h,fillTB placedTB h⟩

end PolyHex.Prescribed.Unnumbered.LocalScheme
