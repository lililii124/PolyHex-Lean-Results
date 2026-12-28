import RealWeights

namespace PolyHex.Prescribed.Unnumbered.Links
open RealWeights
noncomputable section

def step (p a b : Positive) : Positive :=
  ⟨p.val / a.val * b.val, mul_pos (div_pos p.property a.property) b.property⟩

def rescale (p target reference : Positive) : Positive :=
  ⟨target.val / reference.val * p.val,
    mul_pos (div_pos target.property reference.property) p.property⟩

theorem same (a b : Positive) : rescale a b a = b :=
  Subtype.ext (div_mul_cancel₀ b.val a.property.ne')

theorem factor (p a b x y : Positive) :
    (rescale p x y).val / a.val = (rescale (step p a b) x y).val / b.val := by
  change x.val / y.val * p.val / a.val = x.val / y.val * (p.val / a.val * b.val) / b.val
  rw [← mul_assoc (x.val / y.val) (p.val / a.val) b.val,
    mul_div_cancel_right₀ _ b.property.ne',mul_div_assoc]

variable {n : ℕ}

def chain (a b : Fin n → Positive) : ℕ → Positive
  | 0 => ⟨1,one_pos⟩
  | i+1 => if h : i < n then step (chain a b i) (a ⟨i,h⟩) (b ⟨i,h⟩)
      else ⟨1,one_pos⟩

/-- On an interval, skipping a single exchange allows arbitrary positive endpoint data.
For a cycle the two endpoints represent the same triangle. -/
theorem interpolate (a b : Fin n → Positive) (k : Fin n) (start finish : Positive) :
    ∃ f : Fin (n+1) → Positive, f 0 = start ∧ f (Fin.last n) = finish ∧
      ∀ i : Fin n, i ≠ k → (f i.castSucc).val / (a i).val = (f i.succ).val / (b i).val := by
  let p := chain a b
  let f : Fin (n+1) → Positive := fun j =>
    if j.val ≤ k.val then rescale (p j.val) start (p 0)
    else rescale (p j.val) finish (p n)
  refine ⟨f,?_,?_,?_⟩
  · simp [f,same]
  · simp [f,not_le.mpr k.isLt,same]
  intro i ne
  have eq : p (i.val+1) = step (p i.val) (a i) (b i) := by
    dsimp only [p]
    rw [chain,dif_pos i.isLt]
  simp only [f,show i.castSucc.val = i.val from rfl,Fin.val_succ,eq]
  rcases lt_or_gt_of_ne ne with u|u
  · have le : i.val+1 ≤ k.val := u
    rw [if_pos (Nat.le_of_lt u),if_pos le]
    exact factor _ _ _ _ _
  · have lt : k.val < i.val := u
    rw [if_neg lt.not_le,if_neg (Nat.lt_succ_of_lt lt).not_le]
    exact factor _ _ _ _ _

end
end PolyHex.Prescribed.Unnumbered.Links
