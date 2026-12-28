import MachineLoops
import HexCost

namespace PolyHex.Prescribed.Unnumbered.CPU
open Elim Parity
local infixl:65 " ⊕₂ " => addBit
variable {m n : ℕ}

/-- A scan for the pivot, the smaller dense matrix and the new right hand side.
Each entry uses a bounded number of loads and bit operations. -/
def reduceSteps (m n : ℕ) := (m+1)+(1+m*(n+1))+(1+m)+1

/-- The dot product is charged quadratically to include the chains of
successor indices in the sliced vectors. Then copy the solution vector.
A pullback instead scans the actual row list and may prepend one entry. -/
def backSteps (n : ℕ) := (n+1)*(n+1)+(n+2)+3

def roundSteps (m n : ℕ) := reduceSteps m n + backSteps n

def eliminationSteps (m n : ℕ) := m+2+n*roundSteps m n

def eliminate : {n : ℕ} → Mat m n → Bits m → Bill (Result m n)
  | 0, A, b => ⟨solve A b,m+2⟩
  | n+1, A, b =>
    let c := fun i => A i 0
    let w := pivot c
    let D := tab fun i => tab (smaller A w i)
    let d := tab (step c w b)
    let r := eliminate D d
    match r.out with
    | .inl y =>
      let v := atRow w (fun k => dot (tail A k) y) ⊕₂ atRow w b
      ⟨.inl (tab (inject v y)),r.ticks+(reduceSteps m n+backSteps n)⟩
    | .inr l => ⟨.inr (extendRows c w l),r.ticks+(reduceSteps m n+(l.length+3))⟩

theorem leap (m n : ℕ) :
    eliminationSteps m n + roundSteps m n ≤ eliminationSteps m (n+1) := by
  have e : roundSteps m n ≤ roundSteps m (n+1) := by
    have step : n+1 ≤ n+1+1 := Nat.le_succ _
    have p := Nat.mul_le_mul_left m step
    have q := Nat.mul_le_mul step step
    unfold roundSteps reduceSteps backSteps
    omega
  rw [eliminationSteps,eliminationSteps,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _

theorem eliminated (A : Mat m n) (b : Bits m) :
    (eliminate A b).out = solve A b ∧ (eliminate A b).ticks ≤ eliminationSteps m n := by
  induction n generalizing b with
  | zero => simp [eliminate,eliminationSteps]
  | succ n ih =>
    let c := fun i => A i 0
    let w := pivot c
    let D := tab fun i => tab (smaller A w i)
    let d := tab (step c w b)
    obtain ⟨h,e⟩ := ih D d
    have o := correct D d
    rw [eliminate,solve]
    cases k : (eliminate D d).out with
    | inl y =>
      rw [h.symm.trans k]
      exact ⟨rfl,(Nat.add_le_add_right e _).trans (leap m n)⟩
    | inr l =>
      rw [h.symm.trans k] at o ⊢
      have len : l.length ≤ n+1 := o.2
      have less : l.length+3 ≤ backSteps n := by unfold backSteps; omega
      exact ⟨rfl,(Nat.add_le_add e (Nat.add_le_add_left less _)).trans (leap m n)⟩

/-- Verification includes the length bound on rejection witnesses. -/
def verify (A : Mat m n) (b : Bits m) : Result m n → Bill Bool
  | .inl y => ⟨decide (∀ i, dot (A i) y = b i),1+m*((n+1)*(n+1)+1)+(n+1)⟩
  | .inr l => ⟨decide (((∀ j, total l (fun i => A i j) = false) ∧
      total l b = true) ∧ l.length ≤ n+1),1+(n+1)*(l.length+1)+(l.length+1)⟩

theorem verify_ok (A : Mat m n) (b : Bits m) (r : Result m n) :
    (verify A b r).out = true ↔ Accepts A b r := by
  cases r <;> simp only [verify,decide_eq_true_eq,Accepts,OddCertificate]

def verifySteps (m n : ℕ) :=
  1+m*((n+1)*(n+1)+1)+(n+1)+(1+(n+1)*(n+2)+(n+2))

theorem verify_cost (A : Mat m n) (b : Bits m) {r : Result m n} (h : Accepts A b r) :
    (verify A b r).ticks ≤ verifySteps m n := by
  cases r with
  | inl y => exact Nat.le_add_right _ _
  | inr l =>
    have e := Nat.succ_le_succ h.2
    exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) e).trans
      (Nat.le_add_left _ _)

def checked (A : Mat m n) (b : Bits m) : Bill Bool :=
  let r := eliminate A b
  let v := verify A b r.out
  ⟨v.out && r.out.isLeft,r.ticks+v.ticks+1⟩

theorem checked_spec (A : Mat m n) (b : Bits m) :
    (checked A b).out = feasible A b ∧
    (checked A b).ticks ≤ eliminationSteps m n + verifySteps m n + 1 := by
  have ok := correct A b
  obtain ⟨h,e⟩ := eliminated A b
  have v := (verify_ok A b _).mpr ok
  simp only [checked,h,v,Bool.true_and,feasible,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add e (verify_cost _ _ ok)) _

end PolyHex.Prescribed.Unnumbered.CPU
