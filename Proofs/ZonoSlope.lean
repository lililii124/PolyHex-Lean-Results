import GenericHeights

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

theorem upper_term {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (a : ℝ) :
    x*a ≤ max a 0 := by
  rcases le_total a 0 with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos h.1 l).trans (le_max_right _ _)
  exact (mul_le_of_le_one_left l h.2).trans (le_max_left _ _)

theorem until_root {a b t : ℝ} (h : 0 ≤ t) (l : 0 < -a / b → t ≤ -a / b) :
    max (a+t*b) 0 = max a 0 + t*((if 0 < a then 1 else 0)*b +
      (if a = 0 then max b 0 else 0)) := by
  have sign {u v : ℝ} (p : 0 < u) (r : 0 < -u/v → t ≤ -u/v) :
      0 ≤ u+t*v := by
    rcases lt_or_ge v 0 with e|e
    · have a := (le_div_iff_of_neg e).mp (r (div_pos_of_neg_of_neg (neg_neg_of_pos p) e))
      linarith
    exact add_nonneg p.le (mul_nonneg h e)
  rcases lt_trichotomy a 0 with u|u|u
  · have e : 0 ≤ -a+t*(-b) := sign (neg_pos.mpr u) (by simpa only [neg_neg,div_neg,neg_div] using l)
    have k : a+t*b ≤ 0 := by linarith
    simp [max_eq_right k,max_eq_right u.le,not_lt.mpr u.le,u.ne]
  · subst a
    rcases le_total b 0 with l|l
    · simp [max_eq_right l,max_eq_right (mul_nonpos_of_nonneg_of_nonpos h l)]
    simp [max_eq_left l,max_eq_left (mul_nonneg h l)]
  · simp [max_eq_left (sign u l),max_eq_left u.le,u,u.ne']

namespace Data
variable (D : Data n) {w : Params n} {f : Triple n}

theorem level_le (L : Form) (w t : Params n) (h : bounds t) :
    D.level w L (D.point t) ≤ price w t := by
  rw [level,point,add_sub_cancel_left,map_sum,sub_le_iff_le_add,price,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [map_smul,smul_eq_mul]
  have a := upper_term (h j) (D.gain w L j)
  unfold gain at a ⊢
  linarith

def dir (f : Triple n) (k : Fin 3) (a : ℝ) : Form :=
  a • ((LinearMap.proj k : X →ₗ[ℝ] ℝ).comp (D.axes f).symm.toLinearMap)

theorem dir_apply (k : Fin 3) (a : ℝ) (x : X) :
    D.dir f k a x = a * (D.axes f).symm x k := rfl

theorem dir_self (k : Fin 3) (a : ℝ) :
    D.dir f k a (D.edge (f k)) = a := by
  rw [dir_apply,coord_edge]
  simp

theorem dir_off {i k : Fin 3} (a : ℝ) (h : i ≠ k) :
    D.dir f k a (D.edge (f i)) = 0 := by
  rw [dir_apply,coord_edge,Pi.single_eq_of_ne (Ne.symm h),mul_zero]

theorem gain_zero (g : D.generic w) (f : Triple n) (j : Fin n) :
    D.gain w (D.plane w f) j = 0 ↔ j ∈ range f := by
  rw [gain,sub_eq_zero]
  constructor
  · exact fun h => by_contra fun n => g _ _ n h
  rintro ⟨i,rfl⟩
  exact D.exact_on w f i

theorem gain_add (w : Params n) (L M : Form) (t : ℝ) (j : Fin n) :
    D.gain w (L+t • M) j = D.gain w L j+t*M (D.edge j) := by
  simp only [gain,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end Data
end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
