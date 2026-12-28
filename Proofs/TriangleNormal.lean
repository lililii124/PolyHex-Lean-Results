import RationalGeometry
import StellarMap

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical StellarMap

theorem parallel {u v : X} (h : cross u v = 0) (i : Fin 3) : u i • v = v i • u := by
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  simp [cross] at a b c
  funext j
  simp only [Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem normal_ne {t : Fin 3 → X} (hi : AffineIndependent ℝ t) :
    cross (t 1-t 0) (t 2-t 0) ≠ 0 := by
  intro h
  let u := t 1-t 0
  let v := t 2-t 0
  have no : u ≠ 0 := sub_ne_zero.mpr (hi.injective.ne (by decide))
  obtain ⟨i,e⟩ := Function.ne_iff.mp no
  let w : Fin 3 → ℝ := ![v i-u i,-v i,u i]
  have mass : ∑ k, w k = 0 := by simp [w,Fin.sum_univ_three]; ring
  have hw : evaluate t w = 0 := by
    rw [evaluate_apply,Fin.sum_univ_three]
    change (v i-u i) • t 0 + -v i • t 1 + u i • t 2 = 0
    rw [sub_smul,neg_smul]
    have eq : u i • (t 2-t 0) = v i • (t 1-t 0) := parallel h i
    rw [smul_sub,smul_sub] at eq
    rw [show u i • t 2 = v i • t 1 - v i • t 0 + u i • t 0 from sub_eq_iff_eq_add.mp eq]
    abel
  exact e (congrFun (kernel_mass_zero hi mass hw) 2)

theorem dot_pos {u : X} (nz : u ≠ 0) : 0 < dot u u := by
  have nn : 0 ≤ dot u u :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  refine lt_of_le_of_ne nn ?_
  intro e
  apply nz
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg
    (add_nonneg (mul_self_nonneg (u 0)) (mul_self_nonneg (u 1))) (mul_self_nonneg (u 2))).mp e.symm
  obtain ⟨c,d⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp a
  funext i
  fin_cases i
  · exact (mul_self_eq_zero.mp c)
  · exact (mul_self_eq_zero.mp d)
  · exact (mul_self_eq_zero.mp b)

theorem simplex_shift (t : Fin 3 → X) (x : X) :
    x ∈ convexHull ℝ (range t) ↔ ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s ≤ 1 ∧
      x - t 0 = r • (t 1-t 0) + s • (t 2-t 0) := by
  rw [← eval_simplex]
  constructor
  · rintro ⟨w,⟨p,m⟩,rfl⟩
    rw [Fin.sum_univ_three] at m
    refine ⟨w 1,w 2,p 1,p 2,by linarith [p 0],?_⟩
    rw [evaluate_apply,Fin.sum_univ_three,show w 0 = 1 - (w 1+w 2) by linarith,
      sub_smul,add_smul,one_smul,smul_sub,smul_sub]
    abel
  · rintro ⟨r,s,a,b,c,e⟩
    refine ⟨![1-(r+s),r,s],⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr c
      · exact a
      · exact b
    · simp [Fin.sum_univ_three]; ring
    · rw [evaluate_apply,Fin.sum_univ_three]
      change (1-(r+s)) • t 0 + r • t 1 + s • t 2 = x
      rw [sub_smul,add_smul,one_smul,sub_eq_iff_eq_add.mp e,smul_sub,smul_sub]
      abel

end PolyHex.Prescribed.Unnumbered.RatGeom
