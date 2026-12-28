import HingeExit

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

namespace Across
variable (m : Mesh K B C)
include m

theorem private_interior {A D : ↥C} {x : X} (a : x ∈ interior A.val) (d : x ∈ D.val) :
    A = D := by
  have e := FacetGeometry.extreme_interior (m.meet _ A.property _ D.property) a
    ⟨interior_subset a,d⟩
  have sub : A.val ⊆ D.val := e.symm.subset.trans inter_subset_right
  have f := FacetGeometry.extreme_interior (m.meet _ D.property _ A.property)
    (interior_mono sub a) ⟨d,interior_subset a⟩
  exact Subtype.ext (e.symm.trans ((inter_comm _ _).trans f))

theorem local_cover (x : X) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ w ∈ W, ∀ D : ↥C, w ∈ D.val → x ∈ D.val := by
  let I := {D : ↥C // x ∉ D.val}
  let W := (⋃ D : I, D.val.val)ᶜ
  have o : IsOpen W := (isClosed_iUnion_of_finite (fun D : I =>
    (m.compact _ D.val.property).isClosed)).isOpen_compl
  refine ⟨W,o,?_,?_⟩
  · intro h
    obtain ⟨D,d⟩ := mem_iUnion.mp h
    exact D.property d
  intro w h D d
  by_contra n
  exact h (mem_iUnion.mpr ⟨⟨D,n⟩,d⟩)

open HullVertices in
theorem neighbor (cv : Convex ℝ K) (A : ↥C) {y : X} (inK : y ∈ K) (out : y ∉ A.val) :
    ∃ D : ↥C, Facet A.val (A.val ∩ D.val) ∧
      ∃ x ∈ A.val ∩ D.val, ∃ w ∈ openSegment ℝ x y, w ∈ D.val ∧ w ∉ A.val := by
  obtain ⟨H,e⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ A.property,m.convex _ A.property,m.cube _ A.property⟩
  have b := beyond H (show y ∉ H.body by rwa [e])
  rw [e] at b
  obtain ⟨S,s,across⟩ := b
  have ex := s.1.2.2.2
  have fin := (vertices m A.property).1
  have rad := center_radial
    (face_compact (m.compact _ A.property) (m.convex _ A.property) fin s.1.2.2.1 ex)
    s.1.2.2.1 (fin.subset ex.extremePoints_subset_extremePoints) s.1.1
  have a := ex.1 rad.member
  obtain ⟨W,o,h,inc⟩ := local_cover m (center S)
  obtain ⟨w,hw,line⟩ := FacetGeometry.near_point o h y
  have wy := cv.openSegment_subset (within m A.property a) inK line
  have no := across _ rad.member _ line
  obtain ⟨D,d,hit⟩ := (m.cover w).mp wy
  have u := inc w hw ⟨D,d⟩ hit
  have edge := m.meet _ A.property D d
  have all : S ⊆ A.val ∩ D := by
    intro q v
    rcases rad.extend q v with eq|⟨k,mk,l⟩
    · rw [eq]
      exact ⟨a,u⟩
    exact (edge.2 (ex.1 v) (ex.1 mk) ⟨a,u⟩ l).1
  have prop : ProperFace A.val (A.val ∩ D) := by
    refine ⟨⟨_,a,u⟩,?_,(m.convex _ A.property).inter (m.convex _ d),edge⟩
    intro eq
    obtain ⟨p,hp⟩ := m.full A.property
    have same : A = (⟨D,d⟩ : ↥C) := private_interior m hp (eq.symm.subset (interior_subset hp)).2
    exact no ((congrArg Subtype.val same).symm.subset hit)
  have eq := s.2 _ prop all
  exact ⟨⟨D,d⟩,eq ▸ s,_,⟨a,u⟩,w,line,hit,no⟩
end Across

end PolyHex.Prescribed.Unnumbered.Lift
