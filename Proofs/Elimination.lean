import TriangleSystem

namespace PolyHex.Prescribed.Unnumbered.Elim
open Parity
local infixl:65 " ⊕₂ " => addBit
variable {m n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Mat (m n : ℕ) := Fin m → Bits n
abbrev Result (m n : ℕ) := Sum (Bits n) (List (Fin m))

def tab {α : Type} (f : Fin m → α) : Fin m → α :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

theorem tab_eq {α : Type} (f : Fin m → α) : tab f = f := by
  funext i
  simp [tab]

def pivot (c : Bits m) := (List.finRange m).find? c
def atRow (w : Option (Fin m)) (f : Bits m) := (w.map f).getD false

def step (c : Bits m) (w : Option (Fin m)) (f : Bits m) (i : Fin m) :=
  f i ⊕₂ (c i && atRow w f)

def extendRows (c : Bits m) (w : Option (Fin m)) (l : List (Fin m)) :=
  if total l c then w.toList ++ l else l

def tail (A : Mat m (n+1)) (i : Fin m) (j : Fin n) := A i j.succ

def smaller (A : Mat m (n+1)) (w : Option (Fin m)) : Mat m n :=
  fun i j => step (fun k => A k 0) w (fun k => tail A k j) i

def inject (v : Bool) (x : Bits n) : Bits (n+1)
  | ⟨0,_⟩ => v
  | ⟨k+1,h⟩ => x ⟨k,Nat.lt_of_succ_lt_succ h⟩

def solve : {n : ℕ} → Mat m n → Bits m → Result m n
  | 0, _, b => match pivot b with
    | none => .inl (fun _ => false)
    | some i => .inr [i]
  | n+1, A, b =>
    let c := fun i => A i 0
    let w := pivot c
    let D : Mat m n := tab (fun i => tab (smaller A w i))
    let d := tab (step c w b)
    match solve D d with
    | .inl y =>
      let v := atRow w (fun k => dot (tail A k) y) ⊕₂ atRow w b
      .inl (tab (inject v y))
    | .inr l => .inr (extendRows c w l)

def Accepts (A : Mat m n) (b : Bits m) : Result m n → Prop
  | .inl x => ∀ i, dot (A i) x = b i
  | .inr l => OddCertificate A b l ∧ l.length ≤ n+1

theorem zero_col {c : Bits m} (h : pivot c = none) (i) : c i = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h i (List.mem_finRange i))

theorem cancel (c : Bits m) (i) : step c (pivot c) c i = false := by
  unfold step
  cases h : pivot c with
  | none => rw [zero_col h]; rfl
  | some k =>
    have hp : c k = true := List.find?_some h
    change c i ⊕₂ (c i && c k) = false
    rw [hp]
    cases c i <;> rfl

theorem summation (c f : Bits m) (w) (l : List (Fin m)) :
    total l (step c w f) = total l f ⊕₂ (total l c && atRow w f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [total,ih,total,total,step]
    exact (by decide : ∀ a b c d e : Bool, (a ⊕₂ (b && c)) ⊕₂ (d ⊕₂ (e && c)) =
      a ⊕₂ d ⊕₂ ((b ⊕₂ e) && c)) _ _ _ _ _

theorem extend_total (c f : Bits m) (w) (l) :
    total (extendRows c w l) f = total l (step c w f) := by
  rw [summation,extendRows]
  have z : ∀ a : Bool, a ⊕₂ false = a := by decide
  cases total l c
  · exact (z _).symm
  · cases w with
    | none => exact (z _).symm
    | some i =>
      exact (by decide : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a) (f i) (total l f)

theorem size (c : Bits m) (w) (l) : (extendRows c w l).length ≤ l.length + 1 := by
  unfold extendRows
  split
  · cases w <;> simp [Nat.add_comm]
  · omega

theorem commute (A : Mat m (n+1)) (w) (y : Bits n) (i) :
    dot (smaller A w i) y = step (fun k => A k 0) w (fun k => dot (tail A k) y) i := by
  unfold smaller step
  dsimp only
  have z : ∀ a : Bool, a ⊕₂ false = a := by decide
  cases w with
  | none =>
    have none_zero (f : Bits m) : atRow none f = false := rfl
    simp only [none_zero,Bool.and_false,z]
  | some k =>
    cases A i 0
    · simp only [Bool.false_and,z]
    · exact TriangleSystem.dot_add (tail A i) (tail A k) y

theorem certificate_zero (c : Bits m) (l) :
    total (extendRows c (pivot c) l) c = false := by
  rw [extend_total]
  induction l with
  | nil => rfl
  | cons i l ih => rw [total,cancel,ih]; rfl

theorem correct (A : Mat m n) (b : Bits m) : Accepts A b (solve A b) := by
  induction n generalizing b with
  | zero =>
    rw [solve]
    cases h : pivot b with
    | none => exact fun i => (zero_col h i).symm
    | some i =>
      have hb : b i = true := List.find?_some h
      refine ⟨⟨fun j => Fin.elim0 j,?_⟩,le_rfl⟩
      rw [total,hb]
      rfl
  | succ n ih =>
    rw [solve]
    simp only [tab_eq]
    let c := fun i => A i 0
    let w := pivot c
    let D := smaller A w
    let d := step c w b
    have r := ih D d
    cases e : solve D d with
    | inl y =>
      rw [e] at r
      dsimp only [Accepts] at r ⊢
      intro i
      have u : dot (smaller A w i) y = step c w b i := r i
      rw [commute] at u
      exact (by decide : ∀ a b c d e : Bool, b ⊕₂ (a && d) = c ⊕₂ (a && e) →
        (a && (d ⊕₂ e)) ⊕₂ b = c) (c i) (dot (tail A i) y) (b i)
          (atRow w (fun k => dot (tail A k) y)) (atRow w b) u
    | inr l =>
      rw [e] at r
      dsimp only [Accepts] at r ⊢
      obtain ⟨⟨ha,hb⟩,len⟩ := r
      refine ⟨⟨?_,(extend_total c b w l).trans hb⟩,(size c w l).trans (Nat.succ_le_succ len)⟩
      intro j
      refine Fin.cases (certificate_zero c l) (fun k => ?_) j
      exact (extend_total c (fun i => tail A i k) w l).trans (ha k)

def feasible (A : Mat m n) (b : Bits m) : Bool := (solve A b).isLeft

theorem feasible_iff (A : Mat m n) (b : Bits m) : feasible A b = true ↔ Solvable A b := by
  have h := correct A b
  unfold feasible
  cases e : solve A b with
  | inl x =>
    rw [e] at h
    exact iff_of_true rfl ⟨x,h⟩
  | inr l =>
    rw [e] at h
    exact iff_of_false (by intro bad; cases bad) (certificate_sound A b l h.1)

example : feasible (m:=0) (n:=0) (fun _ _ => false) (fun _ => true) = true := by decide
example : feasible (m:=2) (n:=1) (fun _ _ => true) (fun i => decide (i.val = 1)) = false := by decide
example : feasible (m:=2) (n:=2) (fun i j => decide (i = j)) (fun _ => true) = true := by decide
end PolyHex.Prescribed.Unnumbered.Elim
