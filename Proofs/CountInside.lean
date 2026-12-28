import CountDirection

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom
variable {α : Type}

def select (p : α → Bill Bool) : List α → Bill (List α)
  | [] => ⟨[],1⟩
  | a :: l =>
    let x := p a
    let t := select p l
    ⟨if x.out then a :: t.out else t.out,t.ticks+(x.ticks+1)⟩

theorem select_value (p : α → Bill Bool) (v : α → Bool) (e : ∀ a, (p a).out = v a)
    (l : List α) : (select p l).out = l.filter v := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [select,e,ih,List.filter_cons]

theorem select_cost (p : α → Bill Bool) {b : ℕ} (e : ∀ a, (p a).ticks ≤ b)
    (l : List α) : (select p l).ticks ≤ 1+l.length*(b+1) := by
  induction l with
  | nil => simp [select]
  | cons a l ih =>
    simp only [select,List.length_cons,Nat.succ_mul]
    have := e a
    omega

def surfaceWork (w : HexInput) (x : Point) :=
  someTest (List.finRange w.nf) (fun i => onFace w i x)

theorem surface_value (w : HexInput) (x : Point) : (surfaceWork w x).out = boundary w x := by
  apply Bool.eq_iff_iff.mpr
  rw [surfaceWork,some_ok _ (fun i => List.mem_finRange i),boundary,decide_eq_true_eq]

theorem surface_cost (w : HexInput) (x : Point) :
    (surfaceWork w x).ticks = w.nf + 1 := by
  simp only [surfaceWork,someTest,List.length_finRange]

def meets (w : HexInput) (x v : Point) (t : ℚ) : Bill Bool :=
  let p := surfaceWork w (x+t • v)
  ⟨decide (0 < t) && p.out,p.ticks+1⟩

def crossing (w : HexInput) (x v : Point) : Bill ℕ :=
  let d := cuts w.nf
  let s := d.map fun i => time (wall w i) x v
  let u := unique s
  let r := select (meets w x v) u.out
  ⟨r.out.length,2*(d.length+1)+u.ticks+r.ticks+(r.out.length+1)⟩

def crossingSteps (f m : ℕ) :=
  2*(m+1)+(1+m*m)+(1+m*(f+2+1))+(m+1)

theorem crossing_spec (w : HexInput) (x v : Point) :
    (crossing w x v).out = (encounters w x v).card ∧
    (crossing w x v).ticks ≤ crossingSteps w.nf (8*w.nf) := by
  let s := (cuts w.nf).map fun i => time (wall w i) x v
  let p (t : ℚ) := decide (0 < t) && boundary w (x+t • v)
  let q := select (meets w x v) (unique s).out
  have eq : q.out = s.dedup.filter p := by
    apply (select_value (meets w x v) p (fun t => ?_) _).trans
    · rw [unique_eq]
    · simp only [p,meets,surface_value]
  have n : q.out.Nodup := by rw [eq]; exact (List.nodup_dedup s).filter p
  have e : q.out.toFinset = encounters w x v := by
    ext t
    simp [eq,s,p,encounters,present]
  have a : s.length = 8*w.nf := by simp [s,cuts_count]
  have b : (unique s).out.length ≤ 8*w.nf := by
    rw [unique_eq]
    exact (List.dedup_sublist s).length_le.trans_eq a
  have c : q.out.length ≤ 8*w.nf := by
    rw [eq]
    exact (List.length_filter_le _ _).trans ((List.dedup_sublist s).length_le.trans_eq a)
  have g : q.ticks ≤ 1+(8*w.nf)*(w.nf+2+1) := by
    have d (t) : (meets w x v t).ticks ≤ w.nf+2 := by simp [meets,surface_cost]
    exact (select_cost _ d _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _)
  constructor
  · change q.out.length = _
    rw [← e,List.toFinset_card_of_nodup n]
  · change 2*((cuts w.nf).length+1)+(unique s).ticks+q.ticks+(q.out.length+1) ≤ _
    have u := unique_bound s
    rw [a] at u
    rw [cuts_count,crossingSteps]
    omega

def inWork (w : HexInput) (x : Point) : Bill Bool :=
  let s := surfaceWork w x
  if s.out then ⟨true,s.ticks+1⟩ else
    let v := aimWork w x
    let h := crossing w x v.out
    ⟨h.out % 2 == 1,s.ticks+1+v.ticks+h.ticks+1⟩

def inSteps (f : ℕ) := f+1+1+aimSteps (8*f)+crossingSteps f (8*f)+1

theorem in_value (w : HexInput) (x : Point) : (inWork w x).out = inside w x := by
  unfold inWork inside
  simp only [surface_value,aim_value,(crossing_spec w x _).1]
  cases boundary w x <;> rfl

theorem in_cost (w : HexInput) (x : Point) : (inWork w x).ticks ≤ inSteps w.nf := by
  have d := (crossing_spec w x (aimWork w x).out).2
  have e := aim_cost w x
  rw [inWork,inSteps]
  split <;> simp only [surface_cost] <;> omega

end PolyHex.Prescribed.Unnumbered.CPU
