import ShapeControl
namespace PolyHex.Prescribed.Unnumbered.SJ
open Cubical Set HexSupport CubeExample
namespace Zoom

theorem blend_map (t a b k d : ℝ) :
    blend t (k * (a - d)) (k * (b - d)) = k * (blend t a b - d) := by
  unfold blend
  ring

theorem interpolate (z : Zoom) (p : Nodes) (x : X) :
    trilinear (z.nodes p) x = z.apply (trilinear p x) := by
  funext j
  simp only [nodes,Function.comp_apply,apply,trilinear,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,blend_map]

theorem derivative (z : Zoom) (p : Nodes) (x : X) (i) :
    column (z.nodes p) x i = z.factor • column p x i := by
  rw [column,interpolate,interpolate,apply,apply,← smul_sub,sub_sub_sub_cancel_right,column]

theorem volume (k : ℝ) (a b c : X) :
    det (k • a) (k • b) (k • c) = k^3 * det a b c := by
  simp only [det,Pi.smul_apply,smul_eq_mul]
  ring

theorem norm (k : ℝ) (hk : 0 < k) (a : X) : len (k • a) = k * len a := by
  simp only [len,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk.le]

theorem jacobian (z : Zoom) (p : Nodes) (x : X) :
    jac (z.nodes p) x = z.factor^3 * jac p x := by
  simp only [jac,derivative,volume]

theorem orientation (z : Zoom) (p : Nodes) :
    Oriented (z.nodes p) ↔ Oriented p := by
  rw [Oriented,jacobian,mul_pos_iff_of_pos_left (pow_pos z.pos 3)]
  rfl

theorem denominator (z : Zoom) (p : Nodes) (x : X) :
    denom (z.nodes p) x = z.factor^3 * denom p x := by
  simp only [denom,derivative,norm _ z.pos]
  ring

theorem quality (z : Zoom) (p : Nodes) (x : X) :
    scaled (z.nodes p) x = scaled p x := by
  rw [scaled,jacobian,denominator,mul_div_mul_left _ _ (pow_pos z.pos 3).ne']
  rfl
end Zoom
end PolyHex.Prescribed.Unnumbered.SJ
