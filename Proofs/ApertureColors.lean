import PatchPigment
namespace PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
open Set Cubical Frame Gluing.Counts
open Projection (H)
open Turns (Point)
open TetPassage (entry exit v)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

section
open TileCert.TA
theorem colorTA {x : Fin 4 → X} {w : Fin 4 → ℝ} {e : H ≃ₗ[ℝ] H}
    (h : Realizes e.toLinearMap referenceTetra x w) (j : Fin 4) :
    (tunnelA e h.positive).tone (x j) = (passageColor 2 j.val == 1) := by
  have eq : x j = (tunnelA e h.positive).points j.val :=
    (h.vertices j).symm.trans (congrArg _ (baseTA j).symm)
  rw [eq]
  exact tone_at _ _ (show j.val < 16 from by omega)

theorem posInTA (j : Fin 4) :
    physical coords p0 k (4 + j.val) = Aperture.corner (entry false) j := by
  rw [Aperture.formula]
  fin_cases j <;> funext y <;> fin_cases y <;>
    norm_num [physical,coords,List.getD,p4,p5,p6,p7,k,Point.real,
      entry,exit,v,referenceTetra]

theorem bandInTA {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tunnelA e h).Stripes e (entry false) := by
  intro j
  rw [← posInTA]
  exact (tone_at (tunnelA e h) (4+j.val) (show 4+j.val < 16 from by omega)).trans
    (show (passageColor 2 (4+j.val) == 1) = striped j from by revert j;decide)

theorem posOutTA (j : Fin 4) :
    physical coords p0 k (8 + j.val) = Aperture.corner (exit false) j := by
  rw [Aperture.formula]
  fin_cases j <;> funext y <;> fin_cases y <;>
    norm_num [physical,coords,List.getD,p8,p9,p10,p11,k,Point.real,
      entry,exit,v,referenceTetra]

theorem bandOutTA {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tunnelA e h).Stripes e (exit false) := by
  intro j
  rw [← posOutTA]
  exact (tone_at (tunnelA e h) (8+j.val) (show 8+j.val < 16 from by omega)).trans
    (show (passageColor 2 (8+j.val) == 1) = striped j from by revert j;decide)

end

section
open TileCert.TB
theorem colorTB {x : Fin 4 → X} {w : Fin 4 → ℝ} {e : H ≃ₗ[ℝ] H}
    (h : Realizes e.toLinearMap referenceTetra x w) (j : Fin 4) :
    (tunnelB e h.positive).tone (x j) = (passageColor 3 j.val == 1) := by
  have eq : x j = (tunnelB e h.positive).points j.val :=
    (h.vertices j).symm.trans (congrArg _ (baseTB j).symm)
  rw [eq]
  exact tone_at _ _ (show j.val < 16 from by omega)

theorem posInTB (j : Fin 4) :
    physical coords p0 k (4 + j.val) = Aperture.corner (entry false) j := by
  rw [Aperture.formula]
  fin_cases j <;> funext y <;> fin_cases y <;>
    norm_num [physical,coords,List.getD,p4,p5,p6,p7,k,Point.real,
      entry,exit,v,referenceTetra]

theorem bandInTB {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tunnelB e h).Stripes e (entry false) := by
  intro j
  rw [← posInTB]
  exact (tone_at (tunnelB e h) (4+j.val) (show 4+j.val < 16 from by omega)).trans
    (show (passageColor 3 (4+j.val) == 1) = striped j from by revert j;decide)

theorem posOutTB (j : Fin 4) :
    physical coords p0 k (8 + j.val) = Aperture.corner (exit false) j := by
  rw [Aperture.formula]
  fin_cases j <;> funext y <;> fin_cases y <;>
    norm_num [physical,coords,List.getD,p8,p9,p10,p11,k,Point.real,
      entry,exit,v,referenceTetra]

theorem bandOutTB {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tunnelB e h).Stripes e (exit false) := by
  intro j
  rw [← posOutTB]
  exact (tone_at (tunnelB e h) (8+j.val) (show 8+j.val < 16 from by omega)).trans
    (show (passageColor 3 (8+j.val) == 1) = striped j from by revert j;decide)

end

section
open TileCert.PA
theorem colorPA {x : Fin 5 → X} {w : Fin 5 → ℝ} {e : H ≃ₗ[ℝ] H}
    (h : Realizes e.toLinearMap referencePyramid x w) (j : Fin 5) :
    (turn e h.positive).tone (x j) = (pyramidColor j.val == 1) := by
  have eq : x j = (turn e h.positive).points j.val :=
    (h.vertices j).symm.trans (congrArg _ (basePA j).symm)
  rw [eq]
  exact tone_at _ _ (show j.val < 37 from by omega)

theorem posEndPA (j : Fin 4) :
    physical coords p0 k (17 + j.val) = Aperture.corner Turns.exitTri j := by
  rw [Aperture.formula]
  fin_cases j <;> funext y <;> fin_cases y <;>
    norm_num [physical,coords,List.getD,p17,p18,p19,p20,k,Point.real,
      Turns.exitTri,referencePyramid]

theorem bandEndPA {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap Turns.roof) :
    (turn e h).Stripes e Turns.exitTri := by
  intro j
  rw [← posEndPA]
  exact (tone_at (turn e h) (17+j.val) (show 17+j.val < 37 from by omega)).trans
    (show (pyramidColor (17+j.val) == 1) = striped j from by revert j;decide)

end

end PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
