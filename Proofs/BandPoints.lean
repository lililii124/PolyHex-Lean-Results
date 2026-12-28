import ApertureColors
import MirrorBandReferences
import MirrorBandSource

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical TileCert MirrorBand
open Turns (Point)
open TetPassage (entry exit)
noncomputable section

private theorem real_add (p q : Point) (k : ℤ) :
    (Turns.add p q).real k = p.real k + q.real k := by
  funext i
  fin_cases i <;> simp [Point.real,Turns.add,add_div]

private theorem real_scale (s : ℤ) (p : Point) (k : ℤ) :
    (Turns.scale s p).real k = (s : ℝ) • p.real k := by
  funext i
  fin_cases i <;> simp [Point.real,Turns.scale,mul_div_assoc]

private theorem unscale (p : Point) (k s : ℤ) (hs : s ≠ 0) :
    (Turns.scale s p).real (s*k) = p.real k := by
  have nz : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  funext i
  fin_cases i <;> simp [Point.real,Turns.scale,mul_div_mul_left _ _ nz]

private theorem column {x y m : Point} (k u : ℤ) (hu : 0 < u)
    (hm : Turns.scale (1+u) m = Turns.add x (Turns.scale u y)) :
    m.real k = columnPoint (x.real k) (y.real k) u := by
  have nz : 1 + (u : ℝ) ≠ 0 := (add_pos one_pos (Int.cast_pos.mpr hu)).ne'
  have h := congrArg (fun p : Point => p.real k) hm
  simp only [real_scale,real_add,Int.cast_add,Int.cast_one] at h
  rw [columnPoint,← h,inv_smul_smul₀ nz]

def layerId (j : Fin 5) (i : Fin 4) := if j = 0 then i.val else 1 + 4*j.val + i.val
def midId (j i : Fin 4) := 21 + 4*j.val + i.val

def pa (k : ℕ) := PA.coords.getD k PA.p0
def ta (k : ℕ) := TA.coords.getD k TA.p0

theorem layer_at (j : Fin 5) (i : Fin 4) :
    physical PA.coords PA.p0 PA.k (layerId j i) = Turns.layer false j i := by
  have h : pa (layerId j i) = Turns.scale 13 ((Turns.caps false j).vertex i) := by
    fin_cases j <;> fin_cases i <;> rfl
  change (pa _).real (13 * (Turns.turn false).den) = _
  rw [h,unscale _ _ _ (by decide)]
  rfl

theorem mid_at (j i : Fin 4) :
    physical PA.coords PA.p0 PA.k (midId j i) =
      columnPoint (Turns.layer false j.castSucc i) (Turns.layer false j.succ i)
        (if j = 0 then 12 else 1) := by
  have h : Turns.scale (1+turnFactor j) (pa (midId j i)) =
      Turns.add (pa (layerId j.castSucc i)) (Turns.scale (turnFactor j) (pa (layerId j.succ i))) := by
    fin_cases j <;> fin_cases i <;> rfl
  have u := column PA.k (turnFactor j) ((by decide : ∀ j, 0 < turnFactor j) j) h
  rw [cast_factor] at u
  rw [← layer_at,← layer_at]
  exact u

theorem center_at (i : Fin 4) :
    physical TA.coords TA.p0 TA.k (12+i.val) =
      columnPoint (Aperture.corner (entry false) i) (Aperture.corner (exit false) i) 1 := by
  have h : Turns.scale (1+1) (ta (12+i.val)) =
      Turns.add (ta (4+i.val)) (Turns.scale 1 (ta (8+i.val))) := by
    fin_cases i <;> rfl
  have u := column TA.k 1 (by decide) h
  rw [Int.cast_one] at u
  rw [← Patch.posInTA,← Patch.posOutTA]
  exact u

end
end PolyHex.Prescribed.Unnumbered.LocalScheme
