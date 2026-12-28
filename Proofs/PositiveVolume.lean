import ShapeBounds

namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical
open RealWeights (lift lift_last lift_coord)

namespace Volume
noncomputable section

def volume (p : FourNodes) : ℝ := det (p 0 - p 3) (p 1 - p 3) (p 2 - p 3)

theorem continuous : Continuous volume :=
  Sign.cont_det ((continuous_apply 0).sub (continuous_apply 3))
    ((continuous_apply 1).sub (continuous_apply 3)) ((continuous_apply 2).sub (continuous_apply 3))

theorem cycle (a b c : X) : det b c a = det a b c := by unfold det; ring

theorem reverse (a b c : X) : |det c b a| = |det a b c| := by
  rw [show det c b a = -det a b c from by unfold det;ring,abs_neg]

theorem linear (a b c : X) (x y z : ℝ) :
    det (x • a + y • b + z • c) b c = x * det a b c := by
  simp only [det,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem first {a b c : X} {x y z : ℝ} (d : det a b c ≠ 0)
    (e : x • a + y • b + z • c = 0) : x = 0 := by
  have m := linear a b c x y z
  rw [e,show det 0 b c = 0 by simp [det]] at m
  exact (mul_eq_zero.mp m.symm).resolve_right d

theorem independent {p : FourNodes} (h : volume p ≠ 0) : AffineIndependent ℝ p := by
  have hi : LinearIndependent ℝ (fun i => lift (p i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    rw [Fin.sum_univ_four] at hw
    have s : w 0 + w 1 + w 2 + w 3 = 0 := by
      simpa only [Pi.add_apply,Pi.smul_apply,lift_last,smul_eq_mul,mul_one,Pi.zero_apply]
        using congrFun hw 3
    let a := p 0 - p 3
    let b := p 1 - p 3
    let c := p 2 - p 3
    have e : w 0 • a + w 1 • b + w 2 • c = 0 := by
      funext i
      have u : w 0 * p 0 i + w 1 * p 1 i + w 2 * p 2 i + w 3 * p 3 i = 0 := by
        simpa only [Pi.add_apply,Pi.smul_apply,lift_coord,smul_eq_mul,Pi.zero_apply]
          using congrFun hw i.castSucc
      simp only [a,b,c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      linarith only [u,congrArg (fun r => r * p 3 i) s]
    have d : det a b c ≠ 0 := h
    have x := first d e
    have y : w 1 = 0 := first (y:=w 2) (z:=w 0) (show det b c a ≠ 0 by rw [cycle];exact d)
      (by rw [← e]; abel)
    have z : w 2 = 0 := first (y:=w 0) (z:=w 1) (show det c a b ≠ 0 by rw [cycle,cycle];exact d)
      (by rw [← e]; abel)
    intro j
    fin_cases j
    · exact x
    · exact y
    · exact z
    · change w 3 = 0
      linarith
  apply affineIndependent_iff.mpr
  intro s w hsum hw
  apply linearIndependent_iff'.mp hi s w
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change (∑ i ∈ s, w i • lift (p i)) 3 = 0
    simpa only [Finset.sum_apply,Pi.smul_apply,lift_last,smul_eq_mul,mul_one] using hsum
  · simpa only [Finset.sum_apply,Pi.smul_apply,lift_coord,smul_eq_mul] using congrFun hw i

end
end Volume
end PolyHex.Prescribed.Unnumbered.SJ
