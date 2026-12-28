import BoundaryCode

namespace PolyHex.Prescribed.Unnumbered.CPU

/-- A single input-independent polynomial envelope simultaneously
bounds a resource at the actual dimensions and at the padded dimensions. -/
structure Major (a : HexInput → ℕ) (f : ℕ → ℕ) : Prop where
  point : ∀ w, a w ≤ f (bitLength w)
  growth : ∃ b k : ℕ, ∀ t, f t ≤ b*(1+t)^k

namespace Major
variable {a b c : HexInput → ℕ} {f g : ℕ → ℕ}

theorem const (n : ℕ) : Major (fun _ => n) (fun _ => n) :=
  ⟨fun _ => le_rfl,n,0,fun _ => by simp⟩

theorem length : Major bitLength id := ⟨fun _ => le_rfl,1,1,fun i => by simp⟩
theorem nv : Major HexInput.nv id := ⟨Wire.nv,length.growth⟩
theorem nf : Major HexInput.nf id := ⟨Wire.nf,length.growth⟩

theorem padded (u : Major a f) : Major (fun w => f (bitLength w)) f :=
  ⟨fun _ => le_rfl,u.growth⟩

theorem below (u : Major a f) (e : ∀ w, c w ≤ a w) : Major c f :=
  ⟨fun w => (e w).trans (u.point w),u.growth⟩

theorem add (u : Major a f) (v : Major b g) :
    Major (fun w => a w + b w) (fun l => f l + g l) := by
  refine ⟨fun w => Nat.add_le_add (u.point w) (v.point w),?_⟩
  obtain ⟨r,i,p⟩ := u.growth
  obtain ⟨s,j,q⟩ := v.growth
  refine ⟨r+s,i+j,fun l => ?_⟩
  rw [add_mul]
  have h : 0 < 1+l := by omega
  exact Nat.add_le_add
    ((p l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_add_right _ _))))
    ((q l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_add_left _ _))))

theorem mul (u : Major a f) (v : Major b g) :
    Major (fun w => a w * b w) (fun l => f l * g l) := by
  refine ⟨fun w => Nat.mul_le_mul (u.point w) (v.point w),?_⟩
  obtain ⟨r,i,p⟩ := u.growth
  obtain ⟨s,j,q⟩ := v.growth
  refine ⟨r*s,i+j,fun l => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (p _) (q _)

theorem pow (u : Major a f) (k : ℕ) :
    Major (fun w => a w ^ k) (fun l => f l ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simpa only [pow_succ] using ih.mul u

theorem bound (u : Major a f) : ∃ b k : ℕ, ∀ w, a w ≤ b*(1+bitLength w)^k := by
  obtain ⟨r,i,p⟩ := u.growth
  exact ⟨r,i,fun w => (u.point w).trans (p _)⟩

end Major
end PolyHex.Prescribed.Unnumbered.CPU
