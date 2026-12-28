import PatchWeights
import PlacedTables
import WeightsPA
import TilePAFill

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule
open TileCert.PA

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem checkedPA : ∀ t ∈ PA, Checked 37 pyramidColor t := by
  have h : PA.all (fun t => decide (Checked 37 pyramidColor t)) = true := rfl
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

theorem budgetPA : budget pyramidColor PA = 11524 := rfl

theorem placedPA : Placed 37 PA filling (physical coords p0 k) := by
  letI := pointEq
  have h : coords.Nodup := by decide
  exact placed positive h (fun _ => rfl)

theorem fillPA {R : Set X} {v : ℕ → X} {Z : TileRule.Relation}
    {C : TetCover PA.length R} (p : Placed 37 PA C v)
    (lab : ColorChart 37 v pyramidColor Z) (w : Weight) :
    ∃ L : HexFilling R (Fin 11524), BoundaryData (ts := PA) C Z w L := by
  rw [← budgetPA]
  exact p.fill checkedPA (solvePA arithmetic) lab w

theorem instancePA :
    ∃ Z, ColorChart 37 (physical coords p0 k) pyramidColor Z ∧
      ∀ w, ∃ L : HexFilling _ (Fin 11524), BoundaryData (ts := PA) filling Z w L := by
  obtain ⟨Z,h⟩ := chart pyramidColor placedPA.inj
  exact ⟨Z,h,fillPA placedPA h⟩

end PolyHex.Prescribed.Unnumbered.LocalScheme
