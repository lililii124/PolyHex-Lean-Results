import BitMachine
import QuickHex

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom

variable {α : Type}

/-- Run a billed test on every entry. The scan always pays for both
the predicate computation and the update of the running conjunction. -/
def scanAll (g : α → Bill Bool) : List α → Bill Bool
  | [] => ⟨true,1⟩
  | i :: l =>
    let u := g i
    let v := scanAll g l
    ⟨u.out && v.out,v.ticks+(u.ticks+1)⟩

theorem scanAll_ok (g : α → Bill Bool) (l : List α) :
    (scanAll g l).out = true ↔ ∀ i ∈ l, (g i).out = true := by
  induction l with
  | nil => simp [scanAll]
  | cons i l ih => simp [scanAll,ih]

theorem scanAll_ticks (g : α → Bill Bool) (l : List α) (b : ℕ)
    (h : ∀ i, (g i).ticks = b) :
    (scanAll g l).ticks = 1+l.length*(b+1) := by
  induction l with
  | nil => simp [scanAll]
  | cons i l ih => simp only [scanAll,ih,h,List.length_cons,Nat.succ_mul,Nat.add_assoc]

/-- The two closed halfspaces are tested separately. Each vertex
comparison is one fixed-format plane evaluation and sign test. -/
def planeTest (w : HexInput) (i : Fin w.nf × Bool) : Bill Bool :=
  let a := wall w (i,0)
  let g := every (List.finRange w.nv) fun j => decide (a.value (w.point j) ≤ a.d)
  let h := every (List.finRange w.nv) fun j => decide (a.d ≤ a.value (w.point j))
  ⟨g.out || h.out,g.ticks+h.ticks+2⟩

def surveyFace (w : HexInput) (i : Fin w.nf) : Bill Bool :=
  let a := planeTest w (i,false)
  let b := planeTest w (i,true)
  ⟨a.out && b.out,a.ticks+b.ticks+1⟩

def survey (w : HexInput) := scanAll (surveyFace w) (List.finRange w.nf)

def surveySteps (n f : ℕ) :=
  let t := n+1+(n+1)+2
  1+f*(t+t+1+1)

theorem survey_value (w : HexInput) : (survey w).out = supports w := by
  apply Bool.eq_iff_iff.mpr
  rw [survey,scanAll_ok,supports,decide_eq_true_eq]
  simp only [List.mem_finRange,true_implies,surveyFace,planeTest,Bool.and_eq_true,
    Bool.or_eq_true,every_ok _ (fun i => List.mem_finRange i),decide_eq_true_eq,
    Prod.forall,Bool.forall_bool]

theorem survey_cost (w : HexInput) : (survey w).ticks = surveySteps w.nv w.nf := by
  let t := w.nv+1+(w.nv+1)+2
  rw [survey,scanAll_ticks _ _ (t+t+1) (by
    intro i
    simp only [surveyFace,planeTest,every,List.length_finRange,t]),List.length_finRange]
  rfl

theorem survey_registers (w : HexInput) (i : Fin w.nf × Bool) (j : Fin w.nv) :
    Register w ((wall w (i,0)).value (w.point j)) ∧ Register w (wall w (i,0)).d :=
  ⟨.value (.sample _ (RatGeom.initial w j)) _,.shift _⟩

theorem Major.surveySteps_bound :
    Major (fun w => surveySteps w.nv w.nf) (fun l => surveySteps l l) := by
  have t := ((nv.add (const 1)).add (nv.add (const 1))).add (const 2)
  exact (const 1).add (nf.mul (((t.add t).add (const 1)).add (const 1)))

end PolyHex.Prescribed.Unnumbered.CPU
