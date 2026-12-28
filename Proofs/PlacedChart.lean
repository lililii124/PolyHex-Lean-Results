import PatchWeights
import MappedSkin

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Projection TileRule

def usesAll (n : ℕ) (ts : Table) : Bool :=
  (List.range n).all fun k => ts.any fun t => (vertices t).contains k

variable {n : ℕ} {R S U : Set X} {ts : Table} {v : ℕ → X}

theorem Placed.within {C : TetCover ts.length R} (p : Placed n ts C v)
    (all : usesAll n ts = true) : MapsTo v (Iio n) R := by
  intro i hi
  obtain ⟨t,mt,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mt
  obtain ⟨k,e⟩ := row_mem (t := ts.get j) (x := i) (by simpa using hit)
  apply C.subset j
  apply subset_convexHull ℝ
  rw [p.atRow]
  exact ⟨k,congrArg v e⟩

theorem Placed.project {C : TetCover ts.length (closure (interior S \ U))}
    (p : Placed n ts C v) (all : usesAll n ts = true)
    (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap S)
    (cl : IsCompact S) (sub : U ⊆ S) :
    Placed n ts (C.mapRest e pos cl sub) (F e.toLinearMap ∘ v) := by
  have b : closure (interior S \ U) ⊆ S :=
    closure_minimal (diff_subset.trans interior_subset) cl.isClosed
  have a : MapsTo v (Iio n) S := fun _ h => b (p.within all h)
  constructor
  · exact (injOn_of_homogeneous e.injective pos).comp p.inj a
  · intro i
    change F e.toLinearMap ∘ C.v i = _
    rw [p.atRow]
    rfl

/-- The labels in the table are prescribed on the transported vertices.
An extension always exists. A global assembly can also supply its own
relation and use the same local bound. -/
theorem Placed.realization {C : TetCover ts.length (closure (interior S \ U))}
    (p : Placed n ts C v) {c : ℕ → ℕ} (all : usesAll n ts = true)
    (check : ∀ t ∈ ts, Checked n c t) (ok : Solvable RealWeights.arithmetic c ts)
    (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap S)
    (cl : IsCompact S) (sub : U ⊆ S) :
    (∃ Z, ColorChart n (F e.toLinearMap ∘ v) c Z) ∧
    ∀ Z, ColorChart n (F e.toLinearMap ∘ v) c Z →
    ∀ w, ∃ L : HexFilling (closure (interior (F e.toLinearMap '' S) \ F e.toLinearMap '' U))
      (Fin (budget c ts)), BoundaryData (ts := ts) (C.mapRest e pos cl sub) Z w L := by
  have ph := p.project all e pos cl sub
  exact ⟨chart c ph.inj,fun _ lab => ph.fill check ok lab⟩

end PolyHex.Prescribed.Unnumbered.LocalScheme
