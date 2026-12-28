import SampleIndex
import GateTest
import DecideHex

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Cubical Set BoundaryQuads

abbrev triples (n : ℕ) := n * (n*n)
abbrev ABC (n : ℕ) := Fin n × Fin n × Fin n

def encode (n : ℕ) : ABC n ≃ Fin (triples n) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv

def triangleRow {n : ℕ} (w : HexInput) (p : Fin n → Point) (r : ABC n) : Fin 4 → Fin n :=
  if accepts w (p r.1) (p r.2.1) (p r.2.2) then ![r.1,r.2.1,r.2.2,r.1]
  else fun _ => r.1

/-- The matrix compiler for tetrahedra only uses lists of edge and triangle
constraints. A fourth slot repeats the first. A rejected test gives a
constant row of vertices, contributing only the zero-loop convention. -/
def raw (w : HexInput) (n : ℕ) (p : Fin n → Point) (key : Fin w.nv → Fin n) :
    TetTable w.nf (w.nf*4) (triples n) n where
  side := fun i =>
    let j : Fin w.nf × Fin 4 := finProdFinEquiv.symm i
    (key (w.face j.1 j.2), key (w.face j.1 (j.2+1)))
  cut := fun i => (key (w.face i 0),key (w.face i 0))
  corner := fun i => triangleRow w p ((encode n).symm i)

def cache {F q N v : ℕ} (t : TetTable F q N v) : TetTable F q N v :=
  ⟨Elim.tab t.side,Elim.tab t.cut,Elim.tab (fun i => Elim.tab (t.corner i))⟩

theorem cache_eq {F q N v : ℕ} (t : TetTable F q N v) : cache t = t := by
  simp only [cache,Elim.tab_eq]

def table (w : HexInput) := raw w (size w) (point w) (tag w)

def run (w : HexInput) : Bool :=
  let pts := inventory w
  let f : Fin w.nv → Fin pts.length :=
    fun i => ⟨pts.indexOf (w.point i),List.indexOf_lt_length.mpr (initial w i)⟩
  let t := raw w pts.length (Elim.tab pts.get) (Elim.tab f)
  (cache t).check

theorem run_eq (w : HexInput) : run w = (table w).check := by
  simp only [run,cache_eq,Elim.tab_eq]
  rfl

theorem side_entry (w : HexInput) (i : Fin w.nf) (k : Fin 4) :
    (table w).side (finProdFinEquiv (i,k)) =
      (tag w (w.face i k),tag w (w.face i (k+1))) := by
  simp only [table,raw,Equiv.symm_apply_apply]

theorem tri_entry (w : HexInput) (a b c : Fin (size w))
    (h : accepts w (point w a) (point w b) (point w c) = true) :
    (table w).corner (encode _ (a,b,c)) = ![a,b,c,a] := by
  simp only [table,raw,Equiv.symm_apply_apply,triangleRow,h,if_true]

end PolyHex.Prescribed.Unnumbered.RatGeom
