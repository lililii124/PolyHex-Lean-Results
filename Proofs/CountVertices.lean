import MachineLoops
import VertexList

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom

/-- Maximum number of stored records and maximum running time. -/
structure Allowance where
  items : ℕ
  steps : ℕ

def expand (m : ℕ) (a : Allowance) : Allowance :=
  ⟨m*a.items,1+m*(a.steps+a.items+1)+(1+(m*a.items)*(m*a.items))⟩

def Meets (e : Bill (List Point)) (l : List Point) (a : Allowance) :=
  e.out = l ∧ l.length ≤ a.items ∧ e.ticks ≤ a.steps

variable {I : Type}
def pass (l : List I) (g : I → Bill (List Point)) : Bill (List Point) :=
  let s := collect g l
  let u := unique s.out
  ⟨u.out,s.ticks+u.ticks⟩

theorem length_flat {α β : Type} (l : List α) (v : α → List β) {b : ℕ}
    (h : ∀ i, (v i).length ≤ b) : (l.flatMap v).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h i)

theorem pass_spec (l : List I) {g : I → Bill (List Point)} {v : I → List Point} {a}
    (h : ∀ i, Meets (g i) (v i) a) :
    Meets (pass l g) (RatGeom.layer l v) (expand l.length a) := by
  have eq := collected g v (fun i => (h i).1) l
  have b : (collect g l).out.length ≤ l.length*a.items := by
    rw [eq]
    exact length_flat l v (fun i => (h i).2.1)
  refine ⟨?_,layer_bound l v (fun i => (h i).2.1),?_⟩
  · simp only [pass,unique_eq,eq,layer]
  change (collect g l).ticks+(unique (collect g l).out).ticks ≤ _
  apply Nat.add_le_add
  · exact collect_bound g l fun i _ => ⟨(h i).2.2,by rw [(h i).1]; exact (h i).2.1⟩
  · exact (unique_bound _).trans (Nat.add_le_add_left (Nat.mul_le_mul b b) _)

def generate (w : HexInput) : Bill (List Point) :=
  let l := cuts w.nf
  let r := pass l fun i => pass l fun j => pass l fun k =>
    ⟨[Wall.solve (wall w i) (wall w j) (wall w k)],4⟩
  ⟨r.out,l.length+1+r.ticks⟩

def genSteps (m : ℕ) := m+1+(expand m (expand m (expand m ⟨1,4⟩))).steps

theorem generated (w : HexInput) :
    (generate w).out = candidates w ∧ (generate w).ticks ≤ genSteps (8*w.nf) := by
  let l := cuts w.nf
  have hit (i j k) : Meets
      ⟨[Wall.solve (wall w i) (wall w j) (wall w k)],4⟩
      [Wall.solve (wall w i) (wall w j) (wall w k)] ⟨1,4⟩ := ⟨rfl,le_rfl,le_rfl⟩
  have e := pass_spec l fun i => pass_spec l fun j => pass_spec l (hit i j)
  rw [← cuts_count]
  exact ⟨e.1,Nat.add_le_add_left e.2.2 _⟩

end PolyHex.Prescribed.Unnumbered.CPU
