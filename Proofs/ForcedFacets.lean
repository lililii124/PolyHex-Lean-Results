import LiftCellCount
import BoundaryTools

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

/-- No face maximality is assumed. A flat boundary in an exact
convex lifting forces every prescribed panel to be a true facet. -/
theorem RegularLift.forces_facets (d : Domain K) (s : Surface K B)
    (m : Mesh K B C) (r : RegularLift K C h) : TrueFacets K B := by
  have le (x) (a : x ∈ K) : h x ≤ 0 := by
    rcases degenerate_or_negative d r with p|n
    · exact (p x a).le
    exact nonpositive r n a
  apply true_facets_of_extreme d s
  intro v b
  obtain ⟨⟨A,a,face⟩,_⟩ := (m.skin _).mpr ⟨v,b,rfl⟩
  obtain ⟨l,f,sub,e⟩ := r.supports A a
  have eq : IsExtreme ℝ K (equalizer K l (fun _ => 0)) :=
    (View.Sight.tie f zero_aff r.convex.1 (fun x k => (sub x k).trans (le x k))).2
  have inside : equalizer K l (fun _ => 0) ⊆ A := by
    rintro x ⟨k,z⟩
    exact e.subset ⟨k,le_antisymm ((le x k).trans z.ge) (sub x k)⟩
  refine ⟨face.1.2.2.2.1.trans (within m a),?_⟩
  intro x hx y hy z hz line
  have own := e.symm.subset (face.1.2.2.2.1 hz)
  have hit : z ∈ equalizer K l (fun _ => 0) :=
    ⟨own.1,own.2.symm.trans (r.boundary _ ((s.skin z).mpr ⟨v,b,hz⟩))⟩
  obtain ⟨p,q⟩ := eq.2 hx hy hit line
  exact face.1.2.2.2.2 (inside p) (inside q) hz line

theorem RegularLift.input (d : Domain K) (s : Surface K B)
    (m : Mesh K B C) (r : RegularLift K C h) : Admissible K B :=
  ⟨d,s,r.convex.1,((mesh_iff_cycles d s).mp ⟨_,m⟩).1,r.forces_facets d s m⟩

theorem RegularLift.count (d : Domain K) (s : Surface K B)
    (m : Mesh K B C) (r : RegularLift K C h) (large : 6 < B.card) : B.card ≤ C.card :=
  many_cells (r.input d s m) m r large

end PolyHex.Prescribed.Unnumbered.Lift
