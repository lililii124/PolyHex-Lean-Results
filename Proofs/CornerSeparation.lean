import RegularQuality
namespace PolyHex.Prescribed.Unnumbered.SJ.Sign
open Cubical Set CubeExample HexSupport
noncomputable section
variable {p : Corner → X} {w : Corner → ℝ}

def base : Corner := (false,false,false)
def nextBit (i : Fin 3) := flip base i
def low (i : Fin 3) := wall base i
def highFace (i : Fin 3) := wall (true,true,true) i

def Bal (p : Corner → X) (w : Corner → ℝ) : Prop :=
  ∑ u, w u = 0 ∧ ∑ u, w u • p u = 0

theorem eval_zero (b : Bal p w) (L : X →ₗ[ℝ] ℝ) (r : ℝ) :
    ∑ u, w u * (L (p u) - r) = 0 := by
  have e := congrArg L b.2
  rw [map_sum,map_zero] at e
  simp only [map_smul,smul_eq_mul] at e
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,b.1,e,zero_mul,sub_zero]

theorem restrict_face (P : Planes p) (b : Bal p w) (f : Fin 6)
    (sg : ∀ u, ¬ On f u → 0 ≤ w u) : ∀ u, ¬ On f u → w u = 0 := by
  have a (u) (_ : u ∈ (Finset.univ : Finset Corner)) :
      0 ≤ w u * (P.cut f (p u) - P.rhs f) := by
    by_cases h : On f u
    · rw [P.eq f u h,sub_self,mul_zero]
    · exact mul_nonneg (sg u h) (sub_nonneg.mpr (P.pos f u h).le)
  have z := (Finset.sum_eq_zero_iff_of_nonneg a).mp (eval_zero b (P.cut f) (P.rhs f))
  exact fun u h => (mul_eq_zero.mp (z u (Finset.mem_univ _))).resolve_right (sub_ne_zero.mpr
    (P.pos f u h).ne')

theorem corners (P : Planes p) :
    ∃ L : X →ₗ[ℝ] X, (∀ i j, L (p (nextBit i) - p base) j = if i = j then 1 else 0) ∧
      (∀ u j, 0 ≤ L (p u - p base) j) ∧
      (∀ u j, coords u j = true → 0 < L (p u - p base) j) := by
  let R := fun i => P.cut (low i)
  have hz (i) : R i (p base) = P.rhs (low i) :=
    P.eq _ _ ((by decide : ∀ i, On (low i) base) i)
  have hp (u i) (a : coords u i = true) : 0 < R i (p u - p base) := by
    rw [map_sub,hz]
    exact sub_pos.mpr (P.pos _ _ ((by decide : ∀ u i, coords u i = true → ¬ On (low i) u) u i a))
  have diag (i) := hp (nextBit i) i ((by decide : ∀ i, coords (nextBit i) i = true) i)
  let L := LinearMap.pi fun i => (R i (p (nextBit i) - p base))⁻¹ • R i
  have eq (v i) : L v i = (R i (p (nextBit i) - p base))⁻¹ * R i v := rfl
  have pos (u j) (a : coords u j = true) : 0 < L (p u - p base) j := by
    rw [eq]
    exact mul_pos (inv_pos.mpr (diag j)) (hp u j a)
  refine ⟨L,?_,?_,pos⟩
  · intro i j
    rw [eq]
    split
    · subst j
      exact inv_mul_cancel₀ (diag i).ne'
    · rename_i ne
      have k : R j (p (nextBit i)) = P.rhs (low j) :=
        P.eq _ _ ((by decide : ∀ i j, i ≠ j → On (low j) (nextBit i)) i j ne)
      rw [map_sub,map_sub,k,hz,sub_self,mul_zero]
  · intro u j
    by_cases q : coords u j = true
    · exact (pos u j q).le
    have k : R j (p u) = P.rhs (low j) :=
      P.eq _ _ ((by decide : ∀ u j, coords u j ≠ true → On (low j) u) u j q)
    rw [eq,map_sub,map_sub,k,hz,sub_self,mul_zero]

theorem cut_star (P : Planes p) :
    ∃ R : X →ₗ[ℝ] ℝ, ∃ r : ℝ, R (p base) < r ∧ (∀ i, R (p (nextBit i)) = r) ∧
      (∀ u, u ≠ base → (∀ i, u ≠ nextBit i) → r < R (p u)) := by
  obtain ⟨L,diag,nn,pos⟩ := corners P
  have right (v : X) : L (∑ j, v j • (p (nextBit j) - p base)) = v := by
    funext i
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
    · rw [map_smul,Pi.smul_apply,diag,if_pos rfl,smul_eq_mul,mul_one]
    · intro j _ ne
      rw [map_smul,Pi.smul_apply,diag,if_neg ne,smul_zero]
    · exact fun k => (k (Finset.mem_univ _)).elim
  have inj : Function.Injective L := LinearMap.injective_iff_surjective.mpr fun v => ⟨_,right v⟩
  let R : X →ₗ[ℝ] ℝ := ∑ i : Fin 3, (LinearMap.proj i).comp L
  have coord (u) : R (p u) - R (p base) = ∑ j, L (p u - p base) j := by
    rw [← map_sub,show R = _ from rfl,LinearMap.sum_apply]
    rfl
  refine ⟨R,1 + R (p base),by linarith,?_,?_⟩
  · intro i
    have a := coord (nextBit i)
    simp only [diag,Finset.sum_ite_eq,Finset.mem_univ,if_true] at a
    linarith
  · intro u n e
    obtain ⟨i,j,ne,a,b⟩ := (by decide : ∀ u, u ≠ base → (∀ i, u ≠ nextBit i) →
      ∃ i j, i ≠ j ∧ coords u i = true ∧ coords u j = true) u n e
    let v := L (p u - p base)
    have repr : p u - p base = ∑ k, v k • (p (nextBit k) - p base) := inj (right v).symm
    let f := highFace i
    let c := P.cut f
    let r := P.rhs f
    have step : c (p u) = r :=
      P.eq _ _ ((by decide : ∀ u i, coords u i = true → On (highFace i) u) u i a)
    have off : r < c (p base) := P.pos _ _ ((by decide : ∀ i, ¬ On (highFace i) base) i)
    have ac : 0 < ∑ k, v k * (c (p (nextBit k)) - r) := by
      apply Finset.sum_pos'
      · intro k _
        apply mul_nonneg (nn u k)
        by_cases h : On f (nextBit k)
        · exact sub_nonneg.mpr (P.eq _ _ h).ge
        · exact sub_nonneg.mpr (P.pos _ _ h).le
      · refine ⟨j,Finset.mem_univ _,mul_pos (pos u j b) (sub_pos.mpr (P.pos _ _ ?_))⟩
        exact (by decide : ∀ i j, i ≠ j → ¬ On (highFace i) (nextBit j)) i j ne
    have sum := congrArg c repr
    rw [map_sub,step,map_sum] at sum
    simp only [map_smul,smul_eq_mul,map_sub,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at sum ac
    have one : 1 < ∑ j, v j := by
      by_contra h
      have h' := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_pos.mpr off).le
      linarith only [sum,ac,h']
    have eq : R (p u) - R (p base) = ∑ j, v j := coord u
    linarith only [eq,one]

theorem rigid (P : Planes p) (b : Bal p w) (bottom : w base ≤ 0)
    (near : ∀ i, w (nextBit i) ≤ 0)
    (far : ∀ u, u ≠ base → (∀ i, u ≠ nextBit i) → 0 ≤ w u) :
    ∀ u, w u = 0 := by
  obtain ⟨R,r,lo,mid,hi⟩ := cut_star P
  have nn (u) (_ : u ∈ (Finset.univ : Finset Corner)) : 0 ≤ w u * (R (p u) - r) := by
    by_cases k : u = base
    · subst u
      exact mul_nonneg_of_nonpos_of_nonpos bottom (sub_nonpos.mpr lo.le)
    by_cases ex : ∃ i, u = nextBit i
    · obtain ⟨i,rfl⟩ := ex
      rw [mid,sub_self,mul_zero]
    push_neg at ex
    exact mul_nonneg (far u k ex) (sub_nonneg.mpr (hi u k ex).le)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg nn).mp (eval_zero b R r)
  have all (u) (_ : u ∈ (Finset.univ : Finset Corner)) : 0 ≤ -w u := by
    rw [neg_nonneg]
    by_cases k : u = base
    · exact k.symm ▸ bottom
    by_cases ex : ∃ i, u = nextBit i
    · obtain ⟨i,rfl⟩ := ex
      exact near i
    push_neg at ex
    exact ((mul_eq_zero.mp (zero u (Finset.mem_univ _))).resolve_right
      (sub_ne_zero.mpr (hi u k ex).ne')).le
  intro u
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg all).mp
    (by rw [Finset.sum_neg_distrib,b.1,neg_zero]) u (Finset.mem_univ _))

end
end PolyHex.Prescribed.Unnumbered.SJ.Sign
