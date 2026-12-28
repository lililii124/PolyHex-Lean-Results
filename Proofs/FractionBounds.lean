import RationalGeometry
import Mathlib.Data.Nat.Size

namespace PolyHex.Prescribed.Unnumbered.RatGeom

/-- Two signed, possibly unreduced integers. Either sign of a nonzero
denominator is allowed. The budget excludes the sign and one guard bit. -/
def Fits (b : ℕ) (x : ℚ) : Prop :=
  ∃ p d : ℤ, d ≠ 0 ∧ p.natAbs ≤ 2^b ∧ d.natAbs ≤ 2^b ∧ (p:ℚ) / d = x

namespace Fits
variable {b c : ℕ} {x y : ℚ}

theorem weaken (h : Fits b x) (e : b ≤ c) : Fits c x := by
  obtain ⟨p,d,a,u,v,rfl⟩ := h
  have f : (2:ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) e
  exact ⟨p,d,a,u.trans f,v.trans f,rfl⟩

theorem zero (b : ℕ) : Fits b 0 :=
  ⟨0,1,one_ne_zero,Nat.zero_le _,by change 1 ≤ 2^b; exact Nat.succ_le_of_lt (by positivity),by simp⟩

theorem natural {n : ℕ} (h : n ≤ 2^b) : Fits b (n:ℚ) :=
  ⟨n,1,one_ne_zero,h,by change 1 ≤ 2^b; exact Nat.succ_le_of_lt (by positivity),by simp⟩

theorem of_size (a : x.num.natAbs.size ≤ b) (d : x.den.size ≤ b) : Fits b x := by
  refine ⟨x.num,x.den,by exact_mod_cast x.den_ne_zero,(Nat.size_le.mp a).le,
    (Nat.size_le.mp d).le,?_⟩
  rw [← Rat.divInt_eq_div,Rat.num_divInt_den]

theorem times {p q : ℤ} (hp : p.natAbs ≤ 2^b) (hq : q.natAbs ≤ 2^c) :
    (p*q).natAbs ≤ 2^(b+c) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul hp hq

theorem neg (a : Fits b x) : Fits b (-x) := by
  obtain ⟨p,d,h,u,v,rfl⟩ := a
  exact ⟨-p,d,h,by simpa using u,v,by rw [Int.cast_neg,neg_div]⟩

theorem inv (a : Fits b x) : Fits b x⁻¹ := by
  obtain ⟨p,d,h,u,v,rfl⟩ := a
  by_cases e : p = 0
  · simp only [e,Int.cast_zero,zero_div,inv_zero]
    exact zero _
  exact ⟨d,p,e,v,u,(inv_div _ _).symm⟩

theorem mul (a : Fits b x) (t : Fits c y) : Fits (b+c) (x*y) := by
  obtain ⟨p,d,h,u,v,rfl⟩ := a
  obtain ⟨q,f,k,s,l,rfl⟩ := t
  exact ⟨p*q,d*f,mul_ne_zero h k,times u s,times v l,
    by rw [Int.cast_mul,Int.cast_mul,div_mul_div_comm]⟩

theorem div (a : Fits b x) (t : Fits c y) : Fits (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul t.inv

theorem add (a : Fits b x) (t : Fits c y) : Fits (b+c+1) (x+y) := by
  obtain ⟨p,d,h,u,v,rfl⟩ := a
  obtain ⟨q,f,k,s,l,rfl⟩ := t
  refine ⟨p*f+d*q,d*f,mul_ne_zero h k,?_,(times v l).trans ?_,?_⟩
  · refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (times u l) (times v s)).trans ?_)
    rw [pow_succ,Nat.mul_two]
  · exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  · rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      div_add_div _ _ (by exact_mod_cast h) (by exact_mod_cast k)]

theorem sub (a : Fits b x) (t : Fits c y) : Fits (b+c+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add t.neg

end Fits
end PolyHex.Prescribed.Unnumbered.RatGeom
