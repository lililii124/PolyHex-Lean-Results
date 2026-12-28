import SegmentSum
import GenericHeights

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (Z : SumData n)

theorem nonzero {u : X} (h : u ≠ 0) : ∃ M : Form, M u = 1 := by
  obtain ⟨i,r⟩ : ∃ i, u i ≠ 0 := by
    by_contra! e
    exact h (funext e)
  refine ⟨(u i)⁻¹ • (LinearMap.proj i : Form),?_⟩
  exact inv_mul_cancel₀ r

theorem divide (r : Z.reduced) {i j} (e : i ≠ j) :
    ∃ L : Form, L (Z.edge i) = 1 ∧ L (Z.edge j) = 0 := by
  obtain ⟨M,m⟩ := nonzero (r.1 j)
  obtain ⟨P,p⟩ := nonzero (sub_ne_zero.mpr (r.2 i j e (M (Z.edge i))))
  refine ⟨P - P (Z.edge j) • M,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,mul_comm] at p
    exact p
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,m,smul_eq_mul,mul_one,sub_self]

theorem pair_form (r : Z.reduced) {i j} (e : i ≠ j) (x y : ℝ) :
    ∃ L : Form, L (Z.edge i) = x ∧ L (Z.edge j) = y := by
  obtain ⟨M,m,h⟩ := Z.divide r e
  obtain ⟨N,k,l⟩ := Z.divide r (Ne.symm e)
  exact ⟨x • M + y • N,by simp [m,l],by simp [h,k]⟩

def scalar (u : X) : Form where
  toFun v := ∑ i, u i * v i
  map_add' v w := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem all_nonzero (r : Z.reduced) : ∃ M : Form, ∀ i, M (Z.edge i) ≠ 0 := by
  have h (i) : ∃ y, scalar (Z.edge i) y ≠ 0 := by
    obtain ⟨j,k⟩ : ∃ j, Z.edge i j ≠ 0 := by
      by_contra! m
      exact r.1 i (funext m)
    refine ⟨Pi.single j 1,?_⟩
    change (∑ a, Z.edge i a * (Pi.single j 1 : X) a) ≠ 0
    rw [Finset.sum_eq_single j]
    · simpa only [Pi.single_eq_same,mul_one] using k
    · intro b _ m
      simp [Pi.single_eq_of_ne m]
    · simp
  obtain ⟨w,p⟩ := avoid_costs (fun i => scalar (Z.edge i)) h Finset.univ
  refine ⟨scalar w,fun i => ?_⟩
  have e : scalar w (Z.edge i) = scalar (Z.edge i) w := by
    change (∑ a, w a * Z.edge i a) = ∑ a, Z.edge i a * w a
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [e]
  exact p _ (Finset.mem_univ _)

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
