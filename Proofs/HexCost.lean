import Elimination

namespace PolyHex.Prescribed.Unnumbered.Elim
open Parity
local infixl:65 " ⊕₂ " => addBit
variable {m n : ℕ}

/-- Instrumented version. The counter charges one for each AND or XOR in
    a row update, back substitution and certificate pullback. Indices,
    pivot searches, array access and allocation are outside this model. -/
def counted : {n : ℕ} → Mat m n → Bits m → Result m n × ℕ
  | 0, A, b => (solve A b,0)
  | n+1, A, b =>
    let c := fun i => A i 0
    let w := pivot c
    let D : Mat m n := tab (fun i => tab (smaller A w i))
    let d := tab (step c w b)
    let r := counted D d
    let updates := 2 * m * (n+1)
    match r.1 with
    | .inl y =>
      let v := atRow w (fun k => dot (tail A k) y) ⊕₂ atRow w b
      (.inl (tab (inject v y)),r.2 + updates + (if w.isSome then 2*n else 0) + 1)
    | .inr l => (.inr (extendRows c w l),r.2 + updates + l.length)

def gateBound (m n : ℕ) := 2 * (m+1) * n^2

theorem counted_spec (A : Mat m n) (b : Bits m) :
    (counted A b).1 = solve A b ∧ (counted A b).2 ≤ gateBound m n := by
  induction n generalizing b with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    let c := fun i => A i 0
    let w := pivot c
    let D := tab (fun i => tab (smaller A w i))
    let d := tab (step c w b)
    obtain ⟨eq,bd⟩ := ih D d
    have ok := correct D d
    have more : gateBound m n + 2*m*(n+1) + 2*n + 1 ≤ gateBound m (n+1) := by
      unfold gateBound
      nlinarith [Nat.zero_le (m*n)]
    rw [counted,solve]
    cases out : (counted D d).1 with
    | inl y =>
      have sol := eq.symm.trans out
      rw [sol]
      refine ⟨rfl,?_⟩
      change (counted D d).2 + 2*m*(n+1) + (if w.isSome then 2*n else 0) + 1 ≤ _
      split <;> omega
    | inr l =>
      have sol := eq.symm.trans out
      rw [sol]
      rw [sol] at ok
      have size : l.length ≤ n+1 := ok.2
      refine ⟨rfl,?_⟩
      change (counted D d).2 + 2*m*(n+1) + l.length ≤ _
      omega

theorem certificate_length (A : Mat m n) (b : Bits m) (l : List (Fin m))
    (rejected : solve A b = .inr l) : OddCertificate A b l ∧ l.length ≤ n+1 := by
  have h := correct A b
  rw [rejected] at h
  exact h

end PolyHex.Prescribed.Unnumbered.Elim
