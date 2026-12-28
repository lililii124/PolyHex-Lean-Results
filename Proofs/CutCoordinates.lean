import InitialGrid
import FacetGeometry

namespace PolyHex.Prescribed.Unnumbered.OrderedCut
open Set Cubical TrianglePlanes
variable {v w : Fin 4 → X} {M : Fin 4 → X →ₗ[ℝ] ℝ} {c : Fin 4 → ℝ}

def Triangular (v : Fin 4 → X) (M : Fin 4 → X →ₗ[ℝ] ℝ) (c : Fin 4 → ℝ) :=
  ∀ i, c i < M i (v i) ∧ ∀ j, i < j → M i (v j) = c i

theorem expand (iv : AffineIndependent ℝ v) (N : X →ₗ[ℝ] ℝ) (r : ℝ) (x : X) :
    N x - r = ∑ i, bary iv x i * (N (v i) - r) := by
  have h := congrArg N (evaluation iv x)
  simp only [StellarMap.evaluate_apply,map_sum,map_smul,smul_eq_mul] at h
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,h]

theorem diagonal (iv : AffineIndependent ℝ v) (p : Triangular v M c)
    (x : X) (i : Fin 4) (e : ∀ j, j < i → bary iv x j = 0) :
    M i x - c i = bary iv x i * (M i (v i) - c i) := by
  rw [expand iv (M i) (c i) x]
  apply Finset.sum_eq_single i
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with l|l
    · rw [e j l,zero_mul]
    rw [(p i).2 j l,sub_self,mul_zero]
  simp

theorem triangular_coeff (iv : AffineIndependent ℝ v) (p : Triangular v M c)
    (q : Triangular w M c) (k : Fin 4) :
    (∀ j, j < k → bary iv (w k) j = 0) ∧ 0 < bary iv (w k) k := by
  have z : ∀ n : ℕ, ∀ j : Fin 4, j.val = n → j < k → bary iv (w k) j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j h lt
      have a := diagonal iv p (w k) j (fun i u => ih i.val (by omega) i rfl (u.trans lt))
      rw [(q j).2 _ lt,sub_self] at a
      exact (mul_eq_zero.mp a.symm).resolve_right (sub_pos.mpr (p j).1).ne'
  have prev (j) (lt : j < k) := z j.val j rfl lt
  refine ⟨prev,?_⟩
  have a := sub_pos.mpr (q k).1
  rw [diagonal iv p (w k) k prev] at a
  exact (mul_pos_iff_of_pos_right (sub_pos.mpr (p k).1)).mp a

theorem continuous_bary (iv : AffineIndependent ℝ v) (i) :
    Continuous (fun x => bary iv x i) := by
  simp_rw [← equation]
  exact (PlaneCut.linear_continuous _).sub continuous_const

theorem bary_line (iv : AffineIndependent ℝ v) (x y : X) {a b : ℝ} (h : a+b=1) (i) :
    bary iv (a • x+b • y) i = a*bary iv x i + b*bary iv y i := by
  rw [← equation,← equation,← equation,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun t : ℝ => t*d iv i) h]

theorem inside (iv : AffineIndependent ℝ v) (x : X) (a : ∀ i, 0 < bary iv x i) :
    x ∈ interior (Tet v) := by
  let U := ⋂ i, {y | 0 < bary iv y i}
  have op : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_bary iv i)
  have sub : U ⊆ Tet v := by
    intro y hy
    change y ∈ convexHull ℝ (range v)
    rw [← image_univ]
    refine (face_test iv y univ).mpr ⟨fun i => ?_,by simp⟩
    rw [← sub_nonneg,equation]
    exact (show 0 < bary iv y i from mem_iInter.mp hy i).le
  exact interior_maximal sub op (mem_iInter.mpr a)

end PolyHex.Prescribed.Unnumbered.OrderedCut
