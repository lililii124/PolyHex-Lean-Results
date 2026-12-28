import SurveyMachine

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom

/-- The general branch is evaluated only if at least one triangle
fails the support test. Both branches consume the same decoded input. -/
def quickMachine (w : HexInput) : Bill Bool :=
  let t := survey w
  if t.out then ⟨w.nf % 2 == 0,t.ticks+2⟩ else
    let u := machine w
    ⟨u.out,t.ticks+u.ticks+1⟩

def quickExecute (s : Wire.Bits) : Bill Bool :=
  let r := Wire.parser s
  let t := quickMachine r.val
  ⟨t.out,s.length+1+r.ticks+t.ticks+1⟩

theorem quickMachine_value (w : HexInput) : (quickMachine w).out = quickHex w := by
  simp only [quickMachine,survey_value,quickHex,machine_value]
  split <;> rfl

theorem quickMachine_cost (w : HexInput) :
    (quickMachine w).ticks ≤ (machine w).ticks + surveySteps w.nv w.nf + 2 := by
  simp only [quickMachine]
  have t := survey_cost w
  split <;> dsimp only <;> omega

theorem quickExecute_value (w : HexInput) : (quickExecute (Wire.encode w)).out = quickHex w := by
  simp only [quickExecute,Wire.decode,quickMachine_value]

theorem quickExecute_cost (w : HexInput) :
    (quickExecute (Wire.encode w)).ticks ≤
      (execute (Wire.encode w)).ticks + surveySteps w.nv w.nf + 2 := by
  simp only [quickExecute,execute,Wire.decode]
  have h := quickMachine_cost w
  omega

theorem support_path (w : HexInput) (p : supports w = true) :
    (quickExecute (Wire.encode w)).ticks =
      bitLength w+1+bitLength w+(surveySteps w.nv w.nf+2)+1 := by
  simp only [quickExecute,Wire.decode,quickMachine,survey_value,p,if_true,survey_cost]
  rfl

def quickClock (l : ℕ) := clock l + surveySteps l l + 2
def quickWord (l : ℕ) := wordBits l + surveySteps l l + 2

theorem Major.fast :
    Major (fun w => (quickExecute (Wire.encode w)).ticks) quickClock :=
  ((execution.add surveySteps_bound).add (const 2)).below quickExecute_cost

theorem quick_capacity (w : HexInput) :
    (quickExecute (Wire.encode w)).ticks < 2^(quickWord (bitLength w)) ∧
    (∀ q, Register w q →
      q.num.natAbs.size + 1 ≤ quickWord (bitLength w) ∧
      q.den.size + 1 ≤ quickWord (bitLength w)) ∧
    (∀ q r, Register w q → Register w r →
      (q-r).num.natAbs.size + 1 ≤ quickWord (bitLength w) ∧
      (q-r).den.size + 1 ≤ quickWord (bitLength w)) := by
  obtain ⟨_,a,b⟩ := word_capacity w
  refine ⟨?_,?_,?_⟩
  · apply lt_trans _ (nat_bound _)
    have t := Major.fast.point w
    unfold quickClock at t
    unfold quickWord wordBits
    omega
  · intro q h
    obtain ⟨u,v⟩ := a q h
    unfold quickWord
    omega
  · intro q r h k
    obtain ⟨u,v⟩ := b q r h k
    unfold quickWord
    omega

theorem quickWord_major : Major (fun w => quickWord (bitLength w)) quickWord :=
  (word_polynomial.add Major.surveySteps_bound.padded).add (Major.const 2)

def quickBitRun (s : Wire.Bits) : Bill Bool :=
  let r := quickExecute s
  let bits := quickWord s.length
  ⟨r.out,r.ticks*(bits*bits)⟩

theorem quickBitRun_value (w : HexInput) :
    (quickBitRun (Wire.encode w)).out = quickHex w :=
  quickExecute_value w

theorem quickBitRun_correct (w : HexInput) (K B) (h : Represents w K B) :
    (quickBitRun (Wire.encode w)).out = true ↔ ∃ C, Mesh K B C := by
  rw [quickBitRun_value,quick_correct w K B h]

theorem quickBitRun_polytime :
    ∃ a k : ℕ, ∀ w : HexInput, (quickBitRun (Wire.encode w)).ticks ≤ a*(1+bitLength w)^k :=
  (Major.fast.mul (quickWord_major.mul quickWord_major)).bound

theorem quickBitRun_cube : (quickBitRun (Wire.encode UnitTest.unitInput)).out = true :=
  (quickBitRun_value _).trans quick_cube

end PolyHex.Prescribed.Unnumbered.CPU
