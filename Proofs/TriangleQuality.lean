import WeightedTriangle
import MirrorTetStandard

namespace PolyHex.Prescribed.Unnumbered.SJ.Parametric
open Cubical WeightedTriangle
variable {A : Type} [TopologicalSpace A] {v : A → Fin 3 → X} {w : A → Fin 3 → ℝ}

theorem half_node (cv : ∀ i, Continuous (fun a => v a i))
    (cw : ∀ i, Continuous (fun a => w a i)) (pos : ∀ a i, 0 < w a i) (r) :
    Continuous (fun a => WeightedHalf.point (v a) (w a) r) := by
  apply continuous_pi
  intro j
  have nz (a) := RealWeights.raw_positive (v a) (pos a)
    (WeightedHalf.coeff_nonneg r) (WeightedHalf.coeff_active r)
  simp only [RealWeights.raw_last] at nz
  have cj (i) := (continuous_apply j).comp (cv i)
  simp only [Function.comp_def] at cj
  unfold WeightedHalf.point RealWeights.weightedPoint
  apply Continuous.div _ _ (fun a => (nz a).ne') <;>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> fun_prop

theorem half (cv : ∀ i, Continuous (fun a => v a i))
    (cw : ∀ i, Continuous (fun a => w a i))
    (iv : ∀ a, AffineIndependent ℝ (v a)) (pos : ∀ a i, 0 < w a i) (k j) :
    Continuous (fun a => ((WeightedHalf.net (iv a) (pos a)).g k).v j) := by
  simp only [WeightedHalf.net_g,WeightedHalf.corner]
  exact half_node cv cw pos _

theorem triangle (cv : ∀ i, Continuous (fun a => v a i))
    (cw : ∀ i, Continuous (fun a => w a i))
    (iv : ∀ a, AffineIndependent ℝ (v a)) (pos : ∀ a i, 0 < w a i) (k : Index) (j) :
    Continuous (fun a => ((net (iv a) (pos a)).g k).v j) := by
  rcases k with ⟨b,k⟩
  simp only [net_g,halves]
  have d : ∀ a, w a 1 + w a 2 ≠ 0 := fun a => (add_pos (pos a 1) (pos a 2)).ne'
  have parts (i) : Continuous (fun a => part (v a) (w a) b i) := by
    fin_cases i
    · exact cv 0
    · exact cv (tip b)
    · exact (((cw 1).div ((cw 1).add (cw 2)) d).smul (cv 1)).add
        (((cw 2).div ((cw 1).add (cw 2)) d).smul (cv 2))
  have wt (i) : Continuous (fun a => weights (w a) b i) := by
    fin_cases i
    · exact cw 0
    · exact cw (tip b)
    · exact ((cw 1).add (cw 2)).div_const _
  exact half (v:=fun a => part (v a) (w a) b) (w:=fun a => weights (w a) b)
    parts wt (fun a => part_indep (iv a) (pos a) b) (fun a => weights_pos (pos a) b) k j

open MirrorTet
theorem top_vertex {s : A → Fin 3 → ℝ} (cs : ∀ i, Continuous (fun a => s a i))
    (hs : ∀ a i, 0 < s a i) (k : Fin 3) (l : pieces k) (j) :
    Continuous (fun a => ((top (hs a) k).g l).v j) := by
  have w (i : Fin 3) (u : Fin 3) : Continuous (fun a => unitWeights (s a i) u) := by
    fin_cases u
    · exact cs _
    · exact continuous_const
    · exact continuous_const
  fin_cases k
  · exact triangle (v:=fun _ => face 0) (w:=fun a => unitWeights (s a 0))
      (fun _ => continuous_const) (w 0) (fun _ => face_indep 0)
      (fun a => unitWeights_pos (hs a 0)) l j
  · exact half (v:=fun _ => face 1) (w:=fun a => unitWeights (s a 1))
      (fun _ => continuous_const) (w 1) (fun _ => face_indep 1)
      (fun a => unitWeights_pos (hs a 1)) l j
  · exact half (v:=fun _ => face 2) (w:=fun a => unitWeights (s a 2))
      (fun _ => continuous_const) (w 2) (fun _ => face_indep 2)
      (fun a => unitWeights_pos (hs a 2)) l j
end PolyHex.Prescribed.Unnumbered.SJ.Parametric
