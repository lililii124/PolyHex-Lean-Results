import HingeNeighbor

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

namespace FacetSystem
variable (p : FacetSystem B c) (m : Mesh K B C)
include p m

theorem compare (A D : ↥C) (edge : Facet A.val (A.val ∩ D.val) ∨
    Facet D.val (D.val ∩ A.val)) {x : X} (h : x ∈ D.val) : c.eval A x ≤ c.eval D x := by
  obtain ⟨v,e⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ D.property,m.convex _ D.property,m.cube _ D.property⟩
  exact (from_vertices (c.aff A) (c.aff D) v
    (fun u => p.le A D edge _ (by rw [← e]; exact v.extreme u))).1 x (e.symm.subset h)

theorem strict (A D : ↥C) (edge : Facet A.val (A.val ∩ D.val))
    {x : X} (h : x ∈ D.val) (miss : x ∉ A.val) : c.eval A x < c.eval D x := by
  obtain ⟨v,e⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ D.property,m.convex _ D.property,m.cube _ D.property⟩
  have r (u) : v.corner u ∈ D.val.extremePoints ℝ := by rw [← e]; exact v.extreme u
  exact strict_from_vertices (c.aff A) (c.aff D) v (m.convex _ A.property)
    (fun u => p.le A D (.inl edge) _ (r u)) (fun u => p.lt A D edge _ (r u)) (e.symm.subset h) miss

theorem ascent (cv : Convex ℝ K) (A : ↥C) {y : X} (yk : y ∈ K) (out : y ∉ A.val) :
    ∃ D : ↥C, Facet A.val (A.val ∩ D.val) ∧ c.eval A y < c.eval D y := by
  obtain ⟨D,edge,x,hx,w,line,hd,ha⟩ := Across.neighbor m cv A yk out
  have eq := le_antisymm (p.compare m A D (.inl edge) hx.2)
    (p.compare m D A (.inr edge) hx.1)
  have gt := p.strict m A D edge hd ha
  obtain ⟨a,b,_,hb,s,rfl⟩ := line
  rw [(c.aff A).2 _ _ _ _ s,(c.aff D).2 _ _ _ _ s,eq] at gt
  exact ⟨D,edge,(mul_lt_mul_iff_of_pos_left hb).mp (lt_of_add_lt_add_left gt)⟩

theorem maximum_mem (cv : Convex ℝ K) {A : ↥C} {y : X} (yk : y ∈ K)
    (top : ∀ D, c.eval D y ≤ c.eval A y) : y ∈ A.val := by
  by_contra h
  obtain ⟨D,_,j⟩ := p.ascent m cv A yk h
  exact j.not_le (top D)

theorem global_le (cv : Convex ℝ K) (A D : ↥C) {x : X} (hx : x ∈ D.val) :
    c.eval A x ≤ c.eval D x := by
  classical
  have inc : interior D.val ⊆ {y | c.eval A y ≤ c.eval D y} := by
    intro y h
    have ne : (Finset.univ : Finset ↥C).Nonempty := ⟨A,Finset.mem_univ _⟩
    obtain ⟨J,_,e⟩ := Finset.exists_max_image Finset.univ (fun G => c.eval G y) ne
    have j : y ∈ J.val := p.maximum_mem m cv (within m D.property (interior_subset h))
      (fun G => e G (Finset.mem_univ _))
    have same := Across.private_interior m h j
    change c.eval A y ≤ c.eval D y
    rw [same]
    exact e A (Finset.mem_univ _)
  have t := Residue.regular_convex (m.compact _ D.property).isClosed
    (m.convex _ D.property) (m.full D.property)
  exact closure_minimal inc (isClosed_le (c.aff A).1 (c.aff D).1) (t.symm.subset hx)

theorem global_system (cv : Convex ℝ K) : VertexSystem B c := by
  refine ⟨fun A D _ h => p.global_le m cv A D h.1,?_,?_⟩
  · intro A D x h miss
    obtain ⟨G,_,lt⟩ := p.ascent m cv A (within m D.property h.1) miss
    exact lt.trans_le (p.global_le m cv G D h.1)
  intro v hv j A h
  obtain ⟨D,sub,z⟩ := p.zero v hv
  have hit := sub (subset_convexHull ℝ _ (mem_range_self j))
  exact (le_antisymm (p.global_le m cv A D hit) (p.global_le m cv D A h)).trans (z j)

end FacetSystem

end PolyHex.Prescribed.Unnumbered.Lift
