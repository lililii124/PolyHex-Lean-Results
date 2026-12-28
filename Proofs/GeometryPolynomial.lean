import InputPolynomial
import CountSamples

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom

def maxPoints (l : ℕ) := l+(8*l)^3

namespace Major

theorem vertices : Major size maxPoints := by
  have a := nv.add (((const 8).mul nf).pow 3)
  exact a.below size_bound

theorem aim : Major (fun w => aimSteps (8*w.nf)) (fun l => aimSteps (8*l)) := by
  let z := (const 8).mul nf
  have m := z.add (z.mul z)
  have first := (const 2).mul (z.add (const 1))
  have second := (const 3).mul (m.add (const 1))
  have trials' := ((const 2).mul m).add (const 1)
  exact ((first.add second).add ((const 1).add (trials'.mul (m.add (const 2))))).add (const 1)

theorem crosses :
    Major (fun w => crossingSteps w.nf (8*w.nf)) (fun l => crossingSteps l (8*l)) := by
  have z := (const 8).mul nf
  have a := (const 2).mul (z.add (const 1))
  have b := (const 1).add (z.mul z)
  have c := (const 1).add (z.mul ((nf.add (const 2)).add (const 1)))
  exact ((a.add b).add c).add (z.add (const 1))

theorem inside : Major (fun w => inSteps w.nf) inSteps :=
  ((((nf.add (const 1)).add (const 1)).add aim).add crosses).add (const 1)

theorem gate : Major (fun w => gateSteps w.nf) gateSteps :=
  ((((nf.add (const 1)).add (const 1)).add
    ((const 2).mul (((const 8).mul nf).add (const 1)))).add inside).add (const 1)

structure Iteration (s : HexInput → Allowance) (t : ℕ → Allowance) : Prop where
  data : Major (fun w => (s w).items) (fun l => (t l).items)
  time : Major (fun w => (s w).steps) (fun l => (t l).steps)

theorem Iteration.next {s t} (a : Iteration s t) :
    Iteration (fun w => expand (8*w.nf) (s w)) (fun l => expand (8*l) (t l)) := by
  have z := (const 8).mul nf
  have d := z.mul a.data
  have p := (const 1).add (z.mul ((a.time.add a.data).add (const 1)))
  exact ⟨d,p.add ((const 1).add (d.mul d))⟩

theorem candidates :
    Major (fun w => genSteps (8*w.nf)) (fun l => genSteps (8*l)) := by
  have h : Iteration (fun _ => ⟨1,4⟩) (fun _ => ⟨1,4⟩) := ⟨const 1,const 4⟩
  exact (((const 8).mul nf).add (const 1)).add h.next.next.next.time

theorem samples : Major (fun w => sampleSteps w.nv w.nf) (fun l => sampleSteps l l) := by
  have m := ((const 8).mul nf).pow 3
  have s := nv.add m
  have a := (const 1).add (m.mul (inside.add (const 1)))
  have b := (const 2).mul (nv.add (const 1))
  exact ((candidates.add a).add b).add ((const 1).add (s.mul s))

end Major
end PolyHex.Prescribed.Unnumbered.CPU
