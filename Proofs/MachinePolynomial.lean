import GeometryPolynomial
import BoundaryMachine

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom

def rowCount (f v : ℕ) := TetTable.count f (f*4) (triples v)
def clock (l : ℕ) := stepBound l l l (maxPoints l)

namespace Major

theorem triples_bound :
    Major (fun w => triples (size w)) (fun l => triples (maxPoints l)) :=
  vertices.mul (vertices.mul vertices)

theorem stencil :
    Major (fun w => stencilSteps w.nf (size w)) (fun l => stencilSteps l (maxPoints l)) := by
  have p := ((nf.mul (const 4)).add (const 1)).add (nf.add (const 1))
  exact p.add ((const 1).add (triples_bound.mul ((gate.add (const 6)).add (const 1))))

theorem rows :
    Major (fun w => rowCount w.nf (size w)) (fun l => rowCount l (maxPoints l)) :=
  (nf.mul (const 4)).add (nf.add (triples_bound.mul (const (4*(4*4)))))

theorem system {m n : HexInput → ℕ} {M N : ℕ → ℕ} (a : Major m M) (b : Major n N) :
    Major (fun w => Dense.systemSteps (m w) (n w)) (fun l => Dense.systemSteps (M l) (N l)) := by
  have m1 := a.add (const 1)
  have n1 := b.add (const 1)
  have n2 := b.add (const 2)
  have fill := (const 1).add
    (a.mul (((const 1).add (b.mul ((const 1).add (const 1)))).add (const 1)))
  have reduction := ((m1.add ((const 1).add (a.mul n1))).add ((const 1).add a)).add (const 1)
  have out := ((n1.mul n1).add n2).add (const 3)
  have total := (a.add (const 2)).add (b.mul (reduction.add out))
  have ok := ((const 1).add (a.mul ((n1.mul n1).add (const 1)))).add n1
  have no := ((const 1).add (n1.mul n2)).add n2
  exact ((fill.add m1).add ((total.add (ok.add no)).add (const 1))).add (const 1)

theorem assembly :
    Major (fun w => assemblySteps w.nv w.nf (size w)) (fun l => assemblySteps l l (maxPoints l)) := by
  have layout := (const 1).add ((vertices.add nv).mul (vertices.add (const 2)))
  exact (layout.add stencil).add (system rows (vertices.mul vertices))

theorem execution : Major (fun w => (execute (Wire.encode w)).ticks) clock := by
  have read := (length.add (const 1)).add length
  have p := (read.add ((samples.add assembly).add (const 1))).add (const 1)
  exact p.below fun w => (executed w).2

end Major

theorem timing (w : HexInput) : (execute (Wire.encode w)).ticks ≤ clock (bitLength w) :=
  Major.execution.point w

end PolyHex.Prescribed.Unnumbered.CPU
