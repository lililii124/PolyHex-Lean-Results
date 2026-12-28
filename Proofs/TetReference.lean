import PanelQuality

namespace PolyHex.Prescribed.Unnumbered.SJ.Parametric
open Cubical Reflection MirrorTet
variable {A : Type} [TopologicalSpace A] {s : A → Fin 3 → ℝ}

theorem moving_cut (cs : ∀ i, Continuous (fun a => s a i))
    (hs : ∀ a i, 0 < s a i) (k) : Continuous (fun a => cuts (s a) k) := by
  have cut (u v : X) (l : Fin 3) :
      Continuous (fun a => WeightedTriangle.cut u v (s a l) 1) := by
    have d : Continuous (fun a => s a l + 1) := (cs l).add continuous_const
    have nz (a) := (add_pos (hs a l) one_pos).ne'
    exact (((cs l).div d nz).smul continuous_const).add
      ((continuous_const.div d nz).smul continuous_const)
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl|rfl|rfl
  · simp only [cuts_zero]
    exact continuous_const
  · simp only [cuts_one]
    exact cut i m 1
  · simp only [cuts_two]
    exact cut j m 2

noncomputable def template {t : Fin 3 → ℝ} (ht : ∀ k, 0 < t k) :=
  panels (top ht) (cuts t) (cuts_inside ht) (top_side ht) (top_trace ht)

theorem reference_node (cs : ∀ i, Continuous (fun a => s a i))
    (hs : ∀ a i, 0 < s a i) (k u) :
    Continuous (fun a => ((template (hs a)).hex k).cell.corner u) := by
  apply panel (D:=fun a => template (hs a))
  · rintro ⟨l,i⟩ j
    exact top_vertex cs hs l i j
  · rintro ⟨i,b⟩
    exact continuous_const.prod_mk (lift_cont.comp (moving_cut cs hs i)).fst

end PolyHex.Prescribed.Unnumbered.SJ.Parametric
