import CountMatrix
import BoundaryCode
import BoundaryAlgorithm

namespace PolyHex.Prescribed.Unnumbered.CPU
open Elim RatGeom

/-- Materialize both lookups. Access by list position and recovery of a
tag by point equality are charged a full scan for every key. -/
def assembly (w : HexInput) (l : List Point) (h : ∀ i, w.point i ∈ l) : Bill Bool :=
  let p := tab l.get
  let key : Fin w.nv → Fin l.length := tab fun i =>
    ⟨l.indexOf (w.point i),List.indexOf_lt_length.mpr (h i)⟩
  let t := stencil w p key
  let r := Dense.decideSystem t.out
  ⟨r.out,1+(l.length+w.nv)*(l.length+2)+t.ticks+r.ticks⟩

def assemblySteps (n f v : ℕ) :=
  1+(v+n)*(v+2)+stencilSteps f v+
    Dense.systemSteps (TetTable.count f (f*4) (triples v)) (v*v)

theorem assembly_cost (w : HexInput) (l : List Point) (h : ∀ i, w.point i ∈ l) :
    (assembly w l h).ticks ≤ assemblySteps w.nv w.nf l.length := by
  unfold assembly assemblySteps
  exact Nat.add_le_add (Nat.add_le_add_left (stencil_cost _ _ _) _) (Dense.system_cost _)

theorem assembly_value (w : HexInput) (l : List Point) (h : ∀ i, w.point i ∈ l)
    (e : l = inventory w) : (assembly w l h).out = decideHex w := by
  subst l
  rw [decideHex,run_eq]
  simp only [assembly,Dense.system_value,stencil_value,tab_eq]
  rfl

def machine (w : HexInput) : Bill Bool :=
  let s := samples w
  let a := assembly w s.out (by rw [(samples_spec w).1]; exact RatGeom.initial w)
  ⟨a.out,s.ticks+a.ticks+1⟩

theorem machine_value (w : HexInput) : (machine w).out = decideHex w := by
  simp only [machine]
  apply assembly_value
  exact (samples_spec w).1

theorem machine_cost (w : HexInput) :
    (machine w).ticks ≤ sampleSteps w.nv w.nf + assemblySteps w.nv w.nf (size w) + 1 := by
  have e : (samples w).out.length = size w := congrArg List.length (samples_spec w).1
  have h : ∀ i, w.point i ∈ (samples w).out := by rw [(samples_spec w).1]; exact RatGeom.initial w
  have b := assembly_cost w _ h
  rw [e] at b
  exact Nat.add_le_add_right (Nat.add_le_add (samples_spec w).2 b) _

/-- The first pass reads the length. Then the data are decoded and
the decision, including verification of its linear witness, is executed. -/
def execute (s : Wire.Bits) : Bill Bool :=
  let r := Wire.parser s
  let t := machine r.val
  ⟨t.out,s.length+1+r.ticks+t.ticks+1⟩

def stepBound (l n f v : ℕ) :=
  l+1+l+(sampleSteps n f+assemblySteps n f v+1)+1

theorem executed (w : HexInput) :
    (execute (Wire.encode w)).out = decideHex w ∧
    (execute (Wire.encode w)).ticks ≤ stepBound (bitLength w) w.nv w.nf (size w) := by
  simp only [execute,Wire.decode,machine_value]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add_left (machine_cost w) _) _⟩

theorem executable_correct (w : HexInput) (K B) (h : Represents w K B) :
    (execute (Wire.encode w)).out = true ↔ ∃ C, Mesh K B C := by
  rw [(executed w).1,decide_hex_correct w K B h]

end PolyHex.Prescribed.Unnumbered.CPU
