import CountSamples
import CountElimination

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom Elim Parity
variable {v F q N : ℕ}

def record (w : HexInput) (p : Fin v → Point) (i : Fin (triples v)) :
    Bill (Fin 4 → Fin v) :=
  let z := (encode v).symm i
  let r := gateWork w (p z.1) (p z.2.1) (p z.2.2)
  let row : Fin 4 → Fin v := if r.out then ![z.1,z.2.1,z.2.2,z.1] else fun _ => z.1
  ⟨tab row,r.ticks+6⟩

def stencil (w : HexInput) (p : Fin v → Point) (key : Fin w.nv → Fin v) :
    Bill (TetTable w.nf (w.nf*4) (triples v) v) :=
  let a := raw w v p key
  let c := array (record w p)
  ⟨⟨tab a.side,tab a.cut,c.out⟩,w.nf*4+1+(w.nf+1)+c.ticks⟩

def stencilSteps (f v : ℕ) :=
  f*4+1+(f+1)+(1+triples v*(gateSteps f+6+1))

theorem stencil_value (w : HexInput) (p : Fin v → Point) (key : Fin w.nv → Fin v) :
    (stencil w p key).out = raw w v p key := by
  simp only [stencil,tab_eq,array_eq,record,gate_value,raw,triangleRow]

theorem stencil_cost (w : HexInput) (p : Fin v → Point) (key : Fin w.nv → Fin v) :
    (stencil w p key).ticks ≤ stencilSteps w.nf v := by
  apply Nat.add_le_add_left
  exact array_bound (record w p) (fun i => Nat.add_le_add_right (gate_cost w _ _ _) 6)

/-- The original incidence convention reduces to one binary comparison. -/
theorem incidence {n : ℕ} (i j : Fin n) :
    Boundary.point i j = decide (i = j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [decide_eq_false (Fin.succ_ne_zero j).symm]
        rfl
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [decide_eq_false (Fin.succ_ne_zero i)]
        rfl
      | succ j =>
        simp only [Fin.succ_inj]
        exact ih i j

namespace Dense
open TetTable
local infixl:65 " ⊕₂ " => addBit
def bit (a b : Fin v) (k : Fin (v*v)) := decide (col a b = k)

def entry (D : TetTable F q N v) : Row F q N → Fin (v*v) → Bool
  | .inl i => bit (D.side i).1 (D.side i).2
  | .inr (.inl f) => bit (D.cut f).1 (D.cut f).2
  | .inr (.inr (i,a,b,c)) =>
    let z := D.corner i
    fun k => bit (z a) (z b) k ⊕₂ bit (z b) (z c) k ⊕₂ bit (z c) (z a) k

theorem entry_eq (D : TetTable F q N v) (i) : entry D i = D.lhs i := by
  funext j
  rcases i with i|f|⟨k,a,b,c⟩ <;> simp only [entry,lhs,bit,unitRow,incidence]

def build (D : TetTable F q N v) : Bill (Mat (count F q N) (v*v)) :=
  array fun i => array fun j => ⟨entry D (index.symm i) j,1⟩

theorem build_eq (D : TetTable F q N v) : (build D).out = D.mat := by
  simp only [build,array_eq,entry_eq,mat,tab_eq]

def buildSteps (m n : ℕ) := 1+m*(1+n*(1+1)+1)

theorem build_cost (D : TetTable F q N v) :
    (build D).ticks ≤ buildSteps (count F q N) (v*v) := by
  exact array_bound _ fun i => array_bound _ fun _ => le_rfl

def decideSystem (D : TetTable F q N v) : Bill Bool :=
  let A := build D
  let r := checked A.out (rhs (F:=F) (q:=q) (N:=N))
  ⟨(F % 2 == 0) && r.out,A.ticks+(count F q N+1)+r.ticks+1⟩

def systemSteps (m n : ℕ) :=
  buildSteps m n+(m+1)+(eliminationSteps m n+verifySteps m n+1)+1

theorem system_value (D : TetTable F q N v) : (decideSystem D).out = D.check := by
  simp only [decideSystem,build_eq,(checked_spec _ _).1,TetTable.check]

theorem system_cost (D : TetTable F q N v) :
    (decideSystem D).ticks ≤ systemSteps (count F q N) (v*v) :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (build_cost D) _)
    (checked_spec _ _).2) _

end Dense
end PolyHex.Prescribed.Unnumbered.CPU
