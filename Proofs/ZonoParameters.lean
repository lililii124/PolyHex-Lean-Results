import ZonoOptimum

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

def vary (f : Triple n) (u : X) : Params n := ∑ i, Pi.single (f i) (u i)

theorem vary_in (f : Triple n) (u : X) (i : Fin 3) : vary f u (f i) = u i := by
  rw [vary,Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact Pi.single_eq_of_ne (f.injective.ne (Ne.symm h)) _
  · simp

theorem vary_out (f : Triple n) (u : X) {j : Fin n} (h : j ∉ range f) : vary f u j = 0 := by
  rw [vary,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (fun a => h ⟨i,a.symm⟩) _

theorem vary_sum {E : Type} [AddCommGroup E] [Module ℝ E] (v : Fin n → E) (f : Triple n) (u : X) :
    (∑ j, vary f u j • v j) = ∑ i, u i • v (f i) := by
  simp only [vary,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem bounds_mix {u v : Params n} (p : bounds u) (q : bounds v) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (e : a+b = 1) : bounds (a • u + b • v) :=
  fun i => convex_Icc _ _ (p i) (q i) ha hb e

namespace Data
variable (D : Data n) {f : Triple n} {x : X}

theorem point_mix (u v : Params n) (a b : ℝ) (e : a+b = 1) :
    D.point (a • u + b • v) = a • D.point u + b • D.point v := by
  simp only [point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,← Finset.smul_sum,smul_add]
  rw [add_add_add_comm (a • D.origin),← add_smul,e,one_smul]

theorem price_mix (u v w : Params n) (a b : ℝ) :
    price w (a • u + b • v) = a * price w u + b * price w v := by
  simp only [price,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem point_vary (t : Params n) (f : Triple n) (u : X) :
    D.point (t + vary f u) = D.point t + D.axes f u := by
  simp only [point,Pi.add_apply,add_smul,Finset.sum_add_distrib,vary_sum,D.basis,add_assoc]

theorem start_zero (w : Params n) (f : Triple n) (i : Fin 3) :
    D.start w (D.plane w f) (f i) = 0 := by
  simp [start,gain,D.exact_on]

theorem in_box (w : Params n) {u : X} (a : u ∈ CubeExample.cube) :
    bounds (D.start w (D.plane w f) + vary f u) := by
  intro j
  rw [Pi.add_apply]
  by_cases h : j ∈ range f
  · obtain ⟨i,rfl⟩ := h
    rw [D.start_zero,zero_add,vary_in]
    exact ⟨a.1 i,a.2 i⟩
  rw [vary_out _ _ h,add_zero,start]
  split <;> simp

theorem anchor_price (w : Params n) (L : Form) :
    D.level w L (D.point (D.start w L)) = price w (D.start w L) := by
  rw [level,point,add_sub_cancel_left,map_sum,← Finset.sum_sub_distrib,price]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul]
  by_cases h : 0 < D.gain w L j
  · rw [start,if_pos h,max_eq_left h.le,gain]
    ring
  rw [start,if_neg h,max_eq_right (le_of_not_gt h)]
  ring

theorem region_witness {w : Params n} (h : x ∈ D.region w f) :
    ∃ t, bounds t ∧ D.point t = x ∧ price w t = D.level w (D.plane w f) x := by
  obtain ⟨u,a,rfl⟩ := h
  let L := D.plane w f
  let t := D.start w L
  refine ⟨t + vary f u,D.in_box w a,D.point_vary t f u,?_⟩
  have r : price w (t + vary f u) = price w t + L (D.axes f u) := by
    change (∑ j, (t j + vary f u j) * w j) = (∑ j, t j * w j) + _
    simp only [add_mul,Finset.sum_add_distrib]
    congr 1
    change (∑ j, vary f u j • w j) = D.plane w f (D.axes f u)
    rw [vary_sum]
    simp only [plane,LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply,smul_eq_mul]
  change price w (t + vary f u) = D.level w L (D.point t + D.axes f u)
  have e : D.level w L (D.point t) = price w t := D.anchor_price w L
  rw [r,← e,level,level,add_sub_right_comm,map_add]
  ring

end Data
end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
