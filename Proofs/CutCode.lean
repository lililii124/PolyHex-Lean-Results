import CutNested
import CutFace

namespace PolyHex.Prescribed.Unnumbered.OrderedCut
open Set Cubical CutGrid PlaneCut HullVertices
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable (P : Planes Q diag)

abbrev Code (F : ℕ) := Fin 3 → Index F × Bool

noncomputable def code (D : Domain K) (p : P.Keys) : Code F :=
  fun k => let i := (wall P D p k).choose
           (i,p.1.val i)

noncomputable def forms (a : Code F) : Fin 4 → X →ₗ[ℝ] ℝ :=
  Fin.lastCases 0 (fun k => if (a k).2 then P.form (a k).1 else -P.form (a k).1)

noncomputable def values (a : Code F) : Fin 4 → ℝ :=
  Fin.lastCases (-1) (fun k => if (a k).2 then P.offset (a k).1 else -P.offset (a k).1)

theorem order (D : Domain K) (p : P.Keys) :
    Triangular (P.points p) (forms P (code P D p)) (values P (code P D p)) := by
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [forms,values,Fin.lastCases_last,LinearMap.zero_apply]
    exact ⟨by norm_num,fun j h => False.elim ((Fin.le_last j).not_lt h)⟩
  simp only [forms,values,Fin.lastCases_castSucc]
  exact (wall P D p k).choose_spec

theorem distinguish (D : Domain K) : Function.Injective (code P D) := by
  intro p r eq
  have a := order P D p
  have b := order P D r
  rw [eq] at a
  apply P.injective D
  exact Subset.antisymm (contains (P.independent D p) a b (P.contact D p r))
    (contains (P.independent D r) b a (P.contact D r p))

theorem count_codes (F : ℕ) : Fintype.card (Code F) = 4096 * F^3 := by
  rw [Fintype.card_fun,Fintype.card_prod,CutGrid.plane_count,Fintype.card_bool,Fintype.card_fin]
  ring

theorem count (D : Domain K) [Fintype P.Keys] : Fintype.card P.Keys ≤ 4096 * F^3 :=
  (Fintype.card_le_of_injective _ (distinguish P D)).trans_eq (count_codes F)

end PolyHex.Prescribed.Unnumbered.OrderedCut
