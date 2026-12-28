import PatchFactory
import RefinedPA
import RefinedTA
import RefinedTB
import BandBoundary

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Gluing.Counts Projection
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem usesPA : usesAll 37 PA = true := rfl
theorem usesTA : usesAll 16 TA = true := rfl
theorem usesTB : usesAll 16 TB = true := rfl

def turn (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap Turns.roof) : Patch :=
  Patch.project placedPA usesPA checkedPA (solvePA RealWeights.arithmetic)
    e pos Turns.roof_compact Turns.roof_convex (iUnion_subset (Turns.band_sub false))

def tunnelA (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap (Prescribed.Tet TetPassage.v)) : Patch :=
  Patch.project placedTA usesTA checkedTA (solveTA RealWeights.arithmetic)
    e pos (finite_range _).isCompact_convexHull (convex_convexHull ℝ _) (TetPassage.subset false)

def tunnelB (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap (Prescribed.Tet TetPassage.v)) : Patch :=
  Patch.project placedTB usesTB checkedTB (solveTB RealWeights.arithmetic)
    e pos (finite_range _).isCompact_convexHull (convex_convexHull ℝ _) (TetPassage.subset false)

theorem turn_charge (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap Turns.roof) :
    (turn e pos).charge = 11524 := budgetPA

theorem tunnels_charge (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap (Prescribed.Tet TetPassage.v)) :
    (tunnelA e pos).charge = 2666 ∧ (tunnelB e pos).charge = 2666 := ⟨budgetTA,budgetTB⟩

end
end PolyHex.Prescribed.Unnumbered.LocalScheme
