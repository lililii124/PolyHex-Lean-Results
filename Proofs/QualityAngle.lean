import HexJacobian
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace SJ
noncomputable section
open CubeExample (cube corner coords)
open HexSupport (flip)

theorem affine_line (p : Corner → X) (x : X) (i : Fin 3) (r : ℝ) :
    trilinear p (Function.update x i r) =
      trilinear p (Function.update x i 0) + r • column p x i := by
  funext j
  fin_cases i <;> simp [column,trilinear,blend,Function.update] <;> ring

theorem interpolate (p : Corner → X) (u) : trilinear p (corner u) = p u := by
  obtain ⟨a,b,c⟩ := u
  funext j
  cases a <;> cases b <;> cases c <;>
    simp [trilinear,blend,corner,CubeExample.val,coords]

theorem column_edge (p : Corner → X) (u i) :
    column p (corner u) i = p (flip u i) - p u ∨
    column p (corner u) i = -(p (flip u i) - p u) := by
  have e (b : Bool) : Function.update (corner u) i (CubeExample.val b) =
      corner (if coords u i = b then u else flip u i) := by
    funext j
    have step : ∀ (u : Corner) (i j : Fin 3) (b : Bool),
        (if j = i then b else coords u j) =
        coords (if coords u i = b then u else flip u i) j := by decide
    by_cases eq : j = i
    · simpa [corner,Function.update,eq] using congrArg CubeExample.val (step u i j b)
    · simpa [corner,Function.update,eq] using congrArg CubeExample.val (step u i j b)
  have h := e true
  have k := e false
  rw [show CubeExample.val true = 1 by rfl] at h
  rw [show CubeExample.val false = 0 by rfl] at k
  rw [column,h,k,interpolate,interpolate]
  cases coords u i <;> simp

def horizontal : X := ![1,0,0]
def slope (t : ℝ) : X := ![1,t,0]

theorem len_nn (v) : 0 ≤ len v := Real.sqrt_nonneg _
theorem len_sign (v) : len (-v) = len v := by simp [len]
theorem len_slope (t) : 1 ≤ len (slope t) := by
  have h : (1:ℝ) ≤ (slope t 0)^2 + (slope t 1)^2 + (slope t 2)^2 := by
    simp [slope,sq_nonneg]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h

theorem len_z (v : X) : |v 2| ≤ len v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1)])

def bound (t : ℝ) (a b c : X) := |det a b c| ≤ t * (len a * len b * len c)

theorem first_bound (t : ℝ) (ht : 0 < t) (a b c : X)
    (ha : a = horizontal ∨ a = -horizontal)
    (hb : b = slope t ∨ b = -slope t) : bound t a b c := by
  have e : |det a b c| = t * |c 2| := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      simp [det,horizontal,slope,abs_mul,abs_of_pos ht]
  have la : len a = 1 := by
    rcases ha with rfl|rfl <;> simp [len,horizontal]
  have lb : 1 ≤ len b := by
    rcases hb with rfl|rfl
    · exact len_slope t
    · rw [len_sign]
      exact len_slope t
  rw [bound,e,la,one_mul]
  exact mul_le_mul_of_nonneg_left ((len_z c).trans (le_mul_of_one_le_left (len_nn _) lb)) ht.le

theorem bound.cycle {t a b c} (h : bound t a b c) : bound t b c a := by
  unfold bound
  rw [show det b c a = det a b c by unfold det; ring,show len b * len c * len a =
      len a * len b * len c by ring]
  exact h

theorem bound.swap {t a b c} (h : bound t a b c) : bound t b a c := by
  unfold bound
  rw [show det b a c = -det a b c by unfold det; ring,abs_neg,mul_comm (len b)]
  exact h

theorem bad_angle {t : ℝ} (ht : 0 < t) (p : Corner → X) (u a b : Corner)
    (ua : Adj u a) (ub : Adj u b) (h : p a - p u = horizontal) (k : p b - p u = slope t) :
    scaled p (corner u) ≤ t := by
  have axis : ∀ u v : Corner, Adj u v → ∃ i, flip u i = v := by decide
  obtain ⟨i,rfl⟩ := axis u a ua
  obtain ⟨j,rfl⟩ := axis u b ub
  have ne : i ≠ j := by
    rintro rfl
    have e := congrFun (h.symm.trans k) 1
    exact ht.ne e
  have a := column_edge p u i
  have b := column_edge p u j
  rw [h] at a
  rw [k] at b
  let v := column p (corner u)
  have r (l : Fin 3) := first_bound t ht (v i) (v j) (v l) a b
  have bits : bound t (v 0) (v 1) (v 2) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact r 2
    · exact (r 1).swap.cycle
    · exact (r 2).swap
    · exact (ne rfl).elim
    · exact (r 0).cycle.cycle
    · exact (r 1).cycle
    · exact (r 0).swap.cycle.cycle
    · exact (ne rfl).elim
  have nn : 0 ≤ denom p (corner u) :=
    mul_nonneg (mul_nonneg (len_nn _) (len_nn _)) (len_nn _)
  rw [scaled]
  rcases nn.eq_or_lt with e|e
  · rw [← e,div_zero]
    exact ht.le
  exact (div_le_iff₀ e).mpr ((le_abs_self _).trans bits)

end
end SJ
end PolyHex.Prescribed.Unnumbered
