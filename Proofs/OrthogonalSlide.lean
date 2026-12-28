import FlatTransport

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}
open Aperture

variable (P : X →ₗ[ℝ] ℝ) (v m : X)

noncomputable def toPlane (z : X) := z + ((P m - P z) / P v) • v

theorem toPlane_cont : Continuous (toPlane P v m) :=
  continuous_id.add (((continuous_const.sub P.continuous_of_finiteDimensional).div_const _).smul
    continuous_const)

theorem level (n : P v ≠ 0) (z) : P (toPlane P v m z) = P m := by
  rw [toPlane,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,add_sub_cancel]

theorem translate (n : P v ≠ 0) (z : X) (t : ℝ) (e : m-z = t • v) :
    toPlane P v m z = m := by
  rw [toPlane,← map_sub,e,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ n,← e,add_sub_cancel]

theorem toPlane_mix (x y : X) (a b : ℝ) (e : a+b=1) :
    toPlane P v m (a • x + b • y) = a • toPlane P v m x + b • toPlane P v m y := by
  unfold toPlane
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_add a x,smul_add b y,add_add_add_comm (a • x) (_ • (_ • v)) (b • y),
    smul_smul,smul_smul,← add_smul]
  congr 2
  rw [show b = 1-a by linarith]
  ring

theorem nonzero {x y : X} (n : x ≠ y) : normal x y (y-x) ≠ 0 := by
  have h : ∃ i, x i ≠ y i := by
    by_contra! g
    exact n (funext g)
  obtain ⟨i,w⟩ := h
  change (∑ j, (y j-x j)*(y j-x j)) ≠ 0
  exact (Finset.sum_pos' (fun j _ => mul_self_nonneg (y j-x j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr (sub_ne_zero.mpr w.symm)⟩).ne'

theorem at_midpoint {x y : X} (n : x ≠ y) (h : p ∈ segment ℝ x y) :
    toPlane (normal x y) (y-x) ((1/2:ℝ) • (x+y)) p = (1/2:ℝ) • (x+y) := by
  obtain ⟨a,b,_,_,s,rfl⟩ := h
  apply translate _ _ _ (nonzero n) _ ((1/2:ℝ)-b)
  ext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show b = 1-a by linarith]
  ring

end PolyHex.Prescribed.Unnumbered.Unbent
