import WallFormula

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical

theorem negative (b c x : X) :
    form (0 - (b+c)) x = -(form b x + form c x) := by
  change dot (0-(b+c)) x = -(dot b x + dot c x)
  simp [dot]
  ring

theorem walls_criterion {p : Fin 3 → Point} (hi : AffineIndependent ℝ (cast ∘ p)) (x : X) :
    x ∈ convexHull ℝ (range (cast ∘ p)) ↔
      (∀ i, (walls p i).offset ≤ (walls p i).linear x) ∧
      (walls p 0).linear x = (walls p 0).offset := by
  have nz := normal_ne hi
  refine (simplex_shift _ _).trans ((signs nz (x - (cast ∘ p) 0)).trans ?_)
  have rhs : ((∀ i, (walls p i).offset ≤ (walls p i).linear x) ∧
        (walls p 0).linear x = (walls p 0).offset) ↔
      (walls p 0).linear x - (walls p 0).offset = 0 ∧
      0 ≤ (walls p 1).linear x - (walls p 1).offset ∧
      0 ≤ (walls p 2).linear x - (walls p 2).offset ∧
      0 ≤ (walls p 3).linear x - (walls p 3).offset := by
    constructor
    · rintro ⟨f,e⟩
      exact ⟨sub_eq_zero.mpr e,sub_nonneg.mpr (f 1),sub_nonneg.mpr (f 2),sub_nonneg.mpr (f 3)⟩
    · rintro ⟨e,a,b,c⟩
      refine ⟨fun i => sub_nonneg.mp ?_,sub_eq_zero.mp e⟩
      fin_cases i
      · exact e.ge
      · exact a
      · exact b
      · exact c
  rw [rhs]
  simp [walls,through_test,negative,neg_add_eq_sub,sub_nonneg,-zero_sub]
  intros
  constructor <;> intro h <;> linarith only [h]

theorem walls_nonzero {p : Fin 3 → Point} (hi : AffineIndependent ℝ (cast ∘ p)) (i) :
    (walls p i).linear ≠ 0 := by
  let u := cast (p 1) - cast (p 0)
  let v := cast (p 2) - cast (p 0)
  let n := cross u v
  have h : dot n n ≠ 0 := (dot_pos (normal_ne hi)).ne'
  have bu : form (cross v n) u = dot n n := (rotate u v n).symm
  have cv : form (cross n u) v = dot n n := rotate n u v
  have cu : form (cross n u) u = 0 := orthogonal n u
  fin_cases i <;> simp [walls,-zero_sub]
  · apply through_nonzero (x:=n)
    simpa only [cast_cross,cast_sub] using h
  · apply through_nonzero (x:=u)
    simp only [cast_cross,cast_sub]
    exact bu.trans_ne h
  · apply through_nonzero (x:=v)
    simp only [cast_cross,cast_sub]
    exact cv.trans_ne h
  · apply through_nonzero (x:=u)
    simp only [cast_zero,cast_add,cast_cross,cast_sub,negative]
    change -(form (cross v n) u + form (cross n u) u) ≠ 0
    rwa [bu,cu,add_zero,neg_ne_zero]

end PolyHex.Prescribed.Unnumbered.RatGeom
