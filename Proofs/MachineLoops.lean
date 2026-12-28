import Mathlib.Data.List.Dedup
import Elimination

namespace PolyHex.Prescribed.Unnumbered.CPU

/-- Strict evaluation. The result and dynamic number of fixed-format
instructions are kept separately. A list denotes stored records. A
function on a finite ordinal returned by 'array' denotes a dense table. -/
structure Bill (α : Type) where
  out : α
  ticks : ℕ

variable {α β : Type}

/-- Iterate over records, paying for emitted records and loop control.
The first tick initializes the buffer. -/
def collect (g : α → Bill (List β)) : List α → Bill (List β)
  | [] => ⟨[],1⟩
  | a :: l =>
    let u := g a
    let t := collect g l
    ⟨u.out ++ t.out,t.ticks+(u.ticks+u.out.length+1)⟩

theorem collected (g : α → Bill (List β)) (v : α → List β)
    (eq : ∀ a, (g a).out = v a) (l : List α) :
    (collect g l).out = l.flatMap v := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [collect,List.flatMap_cons,eq,ih]

theorem collect_bound (g : α → Bill (List β)) {t b : ℕ} (l : List α)
    (h : ∀ a ∈ l, (g a).ticks ≤ t ∧ (g a).out.length ≤ b) :
    (collect g l).ticks ≤ 1+l.length*(t+b+1) := by
  induction l with
  | nil => simp [collect]
  | cons x l ih =>
    obtain ⟨e,f⟩ := h x (List.mem_cons_self _ _)
    specialize ih (fun a m => h a (List.mem_cons_of_mem _ m))
    simp only [collect,List.length_cons,Nat.succ_mul]
    omega

/-- Deduplicate, keeping the last occurrence. Each membership scan
runs for the length of the current buffer, even after finding a match. -/
def unique [DecidableEq α] : List α → Bill (List α)
  | [] => ⟨[],1⟩
  | x :: l =>
    let u := unique l
    ⟨if x ∈ u.out then u.out else x :: u.out,u.ticks+(u.out.length+1)⟩

theorem unique_eq [DecidableEq α] (l : List α) : (unique l).out = l.dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [unique,ih,List.mem_dedup]
    split
    · rename_i h
      rw [List.dedup_cons_of_mem h]
    · rename_i h
      rw [List.dedup_cons_of_not_mem h]

theorem unique_bound [DecidableEq α] (l : List α) :
    (unique l).ticks ≤ 1+l.length*l.length := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    have le := (List.dedup_sublist l).length_le
    simp only [unique,unique_eq,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

/-- Dense arrays are built once. The sum accounts for the work at
each slot, an indexed write and loop control. -/
def array {n : ℕ} (g : Fin n → Bill α) : Bill (Fin n → α) :=
  let b := Elim.tab g
  ⟨Elim.tab (fun i => (b i).out),1 + ∑ i, ((b i).ticks + 1)⟩

theorem array_eq {n : ℕ} (g : Fin n → Bill α) :
    (array g).out = fun i => (g i).out := by
  simp only [array,Elim.tab_eq]

theorem array_bound {n b : ℕ} (g : Fin n → Bill α) (h : ∀ i, (g i).ticks ≤ b) :
    (array g).ticks ≤ 1+n*(b+1) := by
  simp only [array,Elim.tab_eq]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin n, (b+1) := Finset.sum_le_sum fun i _ => Nat.add_le_add_right (h i) _
    _ = _ := by simp

/-- Finite scans with a single fixed-size test per entry. -/
def every (l : List α) (p : α → Bool) : Bill Bool :=
  ⟨l.all p,l.length+1⟩

def someTest (l : List α) (p : α → Bool) : Bill Bool :=
  ⟨l.any p,l.length+1⟩

theorem every_ok (l : List α) (h : ∀ x, x ∈ l) (p : α → Bool) :
    (every l p).out = true ↔ ∀ x, p x = true := by
  simp [every,h]

theorem some_ok (l : List α) (h : ∀ x, x ∈ l) (p : α → Bool) :
    (someTest l p).out = true ↔ ∃ x, p x = true := by
  simp [someTest,h]

end PolyHex.Prescribed.Unnumbered.CPU
