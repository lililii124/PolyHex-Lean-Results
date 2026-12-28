import TriangleQuality

namespace PolyHex.Prescribed.Unnumbered.SJ.Parametric
open Cubical Set Reflection
variable {A ι κ τ : Type} [TopologicalSpace A] {P : Supports ι}

theorem flat_cont : Continuous flat := flat.toLinearMap.continuous_of_finiteDimensional
theorem lift_cont : Continuous flat.symm :=
  flat.symm.toLinearMap.continuous_of_finiteDimensional
theorem flip_cont : Continuous flatFlip :=
  flatFlip.toLinearMap.continuous_of_finiteDimensional

theorem stack {x y : A → Fin 4 → X} (cx : ∀ j, Continuous (fun a => x a j))
    (cy : ∀ j, Continuous (fun a => y a j)) (u) :
    Continuous (fun a => HexSupport.stack (x a) (y a) u) := by
  by_cases b : u.2.2
  · simp only [HexSupport.stack,if_pos b]
    exact cy _
  · simp only [HexSupport.stack,if_neg b]
    exact cx _

theorem middle {v : A → X} (cv : Continuous v) :
    Continuous (fun a => flat (q P (flat.symm (v a)))) := by
  apply flat_cont.comp
  have h := lift_cont.comp cv
  exact ((continuous_const.smul h.fst).prod_mk
    (continuous_const.add (continuous_const.mul (h.snd.sub continuous_const))))

theorem inner {v : A → X} (cv : Continuous v) (up : ∀ a, 0 ≤ (flat.symm (v a)).2) :
    Continuous (fun a => flat (r P (flat.symm (v a)),0)) := by
  have h := lift_cont.comp cv
  have nz (a) : 3 * P.η + (flat.symm (v a)).2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) P.pos) (up a)).ne'
  have d : Continuous (fun a => k₀ P (flat.symm (v a))) :=
    continuous_const.div (continuous_const.add h.snd) nz
  exact flat_cont.comp ((d.smul h.fst).prod_mk continuous_const)

theorem side {g : A → Quad} (c : ∀ j, Continuous (fun a => (g a).v j))
    (i : A → ι) (face : ∀ a, ∀ v ∈ flat.symm '' (g a).body,
      P.n (i a) v.1 + P.a (i a) * v.2 = P.c (i a))
    (up : ∀ a, ∀ v ∈ flat.symm '' (g a).body, 0 ≤ v.2) (m b : Bool) (u) :
    Continuous (fun a => (sideSolid P (g a) (i a) (face a) (up a) m b).cell.corner u) := by
  have mid (j) := middle (P:=P) (c j)
  have inn (j) := inner (P:=P) (c j) (fun a => up a _
    ⟨_,subset_convexHull ℝ _ (mem_range_self j),rfl⟩)
  have lay : Continuous (fun a => (layerSolid P (g a) (i a) (face a) (up a) b).cell.corner u) := by
    cases b
    · simp only [layerSolid,Bool.false_eq_true,if_false,solidA_ordered_corner]
      exact stack c mid u
    · simp only [layerSolid,if_true,solidB_ordered_corner]
      exact stack mid inn u
  cases m
  · exact lay
  · simp only [sideSolid,if_true,SolidHex.linear_corner]
    exact flip_cont.comp lay

theorem end_line {v : A → Plane} (c : Continuous v) (j : Fin 4) :
    Continuous (fun a => beltEnd P (v a) j) :=
  flat_cont.comp ((continuous_const.smul c).prod_mk continuous_const)

theorem panel {D : A → Panels P κ τ}
    (g : ∀ i j, Continuous (fun a => ((D a).g i).v j))
    (e : ∀ i, Continuous (fun a => (D a).edge i)) (s : Slot κ τ) (u) :
    Continuous (fun a => ((D a).hex s).cell.corner u) := by
  rcases s with ⟨m,b,i⟩|j
  · exact side (P:=P) (g:=fun a => (D a).g i) (g i)
      (fun a => (D a).wall i) (fun a => (D a).equation i)
      (fun a => (D a).patch_up i) m b u
  · simp only [Panels.hex,beltHex_corner]
    exact stack (x:=fun a => beltEnd P ((D a).edge j).1)
      (y:=fun a => beltEnd P ((D a).edge j).2)
      (end_line (P:=P) (e j).fst) (end_line (P:=P) (e j).snd) u

end PolyHex.Prescribed.Unnumbered.SJ.Parametric
