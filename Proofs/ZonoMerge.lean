import SegmentSum

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (Z : SumData n) {i j : Fin n} {a : ℝ}

def merge (i j : Fin n) (a : ℝ) : SumData n where
  origin := Z.origin + min a 0 • Z.edge j
  edge k := if k = i then 0 else if k = j then (1 + |a|) • Z.edge j else Z.edge k

theorem merge_point (ne : i ≠ j) (p : Z.edge i = a • Z.edge j)
    {t u : Params n} (l : ∀ k, k ≠ i → k ≠ j → t k = u k)
    (b : t i * a + t j = min a 0 + u j * (1 + |a|)) :
    Z.point t = (Z.merge i j a).point u := by
  let W := Z.merge i j a
  have term (k) :
      t k • Z.edge k - u k • W.edge k =
        (if i = k then (t i * a) • Z.edge j else 0) +
        (if j = k then (t j - u j * (1 + |a|)) • Z.edge j else 0) := by
    by_cases e : k = i
    · subst k
      simp [W,merge,p,Ne.symm ne,mul_smul]
    by_cases q : k = j
    · subst k
      simp [W,merge,e,ne,sub_smul,mul_smul]
    simp [W,merge,e,q,Ne.symm e,Ne.symm q,l k e q]
  have h : (∑ k, t k • Z.edge k) - (∑ k, u k • W.edge k) = min a 0 • Z.edge j := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [term]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,← add_smul]
    congr 1
    linarith
  rw [point,point,sub_eq_iff_eq_add.mp h,← add_assoc]
  rfl

theorem merge_solid (ne : i ≠ j) (p : Z.edge i = a • Z.edge j) :
    (Z.merge i j a).solid = Z.solid := by
  ext x
  constructor
  · rintro ⟨u,m,rfl⟩
    let r := if 0 ≤ a then u j else 1 - u j
    let t : Params n := fun b => if b = i then r else u b
    have k : bounds t := by
      intro b
      by_cases e : b = i
      · subst b
        rw [show t i = r from if_pos rfl]
        unfold r
        split
        · exact m j
        exact ⟨sub_nonneg.mpr (m j).2,sub_le_self _ (m j).1⟩
      simpa only [t,if_neg e] using m b
    refine ⟨t,k,Z.merge_point ne p (fun b e _ => if_neg e) ?_⟩
    simp only [t,if_pos rfl,if_neg (Ne.symm ne),r]
    split
    next h => rw [abs_of_nonneg h,min_eq_right h]; ring
    next h => rw [abs_of_neg (lt_of_not_ge h),min_eq_left (lt_of_not_ge h).le]; ring
  rintro ⟨t,m,rfl⟩
  let v := (t i * a + t j - min a 0)/(1+|a|)
  have g : 0 < 1 + |a| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have k : v ∈ Icc (0:ℝ) 1 := by
    have l : t i ∈ Icc (0:ℝ) 1 := m i
    have y : t j ∈ Icc (0:ℝ) 1 := m j
    refine ⟨div_nonneg ?_ g.le,(div_le_iff₀ g).mpr ?_⟩
    · rcases le_total 0 a with h|h
      · rw [min_eq_right h,sub_zero]
        exact add_nonneg (mul_nonneg l.1 h) y.1
      rw [min_eq_left h]
      nlinarith only [l.2,y.1,h]
    · rcases le_total 0 a with h|h
      · rw [min_eq_right h,abs_of_nonneg h]
        nlinarith only [l.2,y.2,h]
      rw [min_eq_left h,abs_of_nonpos h]
      nlinarith only [l.1,y.2,h]
  let u : Params n := fun b => if b = j then v else t b
  have z : u j = v := if_pos rfl
  refine ⟨u,?_,(Z.merge_point ne p (fun b _ h => (if_neg h).symm) ?_).symm⟩
  · intro b
    by_cases e : b = j
    · subst b
      rwa [z]
    simpa only [u,if_neg e] using m b
  rw [if_pos rfl,show v * (1 + |a|) = t i * a + t j - min a 0 from div_mul_cancel₀ _ g.ne']
  ring

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
