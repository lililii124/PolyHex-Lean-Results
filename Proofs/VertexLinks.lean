import DoubleHub
import IncidentCells
import LocalExceptions

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D : ↥C} {x : X}

theorem contact_line (m : Mesh K B C) (a : A ≠ D)
    (n : ¬ Neighbors A D) : Collinear ℝ (A.val ∩ D.val) := by
  rcases (A.val ∩ D.val).eq_empty_or_nonempty with z|p
  · rw [z]
    exact collinear_empty ℝ X
  have r : ProperFace A.val (A.val ∩ D.val) := by
    refine ⟨p,?_,(m.convex _ A.property).inter (m.convex _ D.property),
      m.meet _ A.property _ D.property⟩
    intro eq
    obtain ⟨y,hy⟩ := m.full A.property
    exact a (private_interior m hy (eq.symm.subset (interior_subset hy)).2)
  obtain ⟨H,e⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ A.property,m.convex _ A.property,m.cube _ A.property⟩
  obtain ⟨S,f,inc⟩ := FacetGeometry.larger_facet H (by rw [e]; exact r :
    ProperFace H.body (A.val ∩ D.val))
  rw [e] at f
  obtain ⟨q,eq⟩ := quadrilateral m A f
  have ex := r.2.2.2.mono f.1.2.2.2.1 inc
  have no : ¬ S ⊆ A.val ∩ D.val := by
    intro h
    apply n
    unfold Neighbors
    rw [← Subset.antisymm h inc]
    exact f
  rw [← eq] at ex no
  rcases (contact_iff q r.2.2.1).mpr ⟨ex,no⟩ with u|⟨i,u⟩|⟨i,u⟩
  · exact (p.ne_empty u).elim
  · rw [u]; exact collinear_singleton ℝ _
  · rw [u,side,← convexHull_pair]
    exact collinear_of_span (collinear_pair ℝ _ _) (convexHull_subset_affineSpan _)

theorem local_owner (m : Mesh K B C) {W : Set X} (o : IsOpen W)
    (sub : ∀ y ∈ W, ∀ U : ↥C, y ∈ U.val → x ∈ U.val)
    {z : X} (zw : z ∈ W) (loc : LocalKernel K z)
    (P : ↥C → Prop)
    (step : ∀ U V : ↥C, Neighbors U V → x ∈ U.val → x ∈ V.val → P U → P V)
    (a : z ∈ A.val) (b : z ∈ D.val) : P A ↔ P D := by
  let J := {U : ↥C // x ∈ U.val}
  let F : J → Set X := fun U => U.val.val
  let S := ⋃ U, F U
  have inc : S ⊆ K := by
    intro y hy
    obtain ⟨U,h⟩ := mem_iUnion.mp hy
    exact within m U.val.property h
  have near : W ∩ K ⊆ S := by
    rintro y ⟨yw,yk⟩
    obtain ⟨U,u,h⟩ := (m.cover _).mp yk
    exact mem_iUnion.mpr ⟨⟨⟨U,u⟩,sub y yw ⟨U,u⟩ h⟩,h⟩
  have t : LocalKernel S z := Topp.smallerKernel loc inc ⟨W,o,zw,near⟩
  have thin (U V : J) (p : P U.val) (n : ¬ P V.val) : Collinear ℝ (F U ∩ F V) :=
    contact_line m (fun e => n (e ▸ p)) (fun e => n (step U.val V.val e U.property V.property p))
  exact local_colors F (fun U => (m.compact _ U.val.property).isClosed)
    (fun U => m.convex _ U.val.property) (fun U => m.full U.val.property)
    (fun _ => mem_iUnion) (fun U => P U.val) thin t
    ⟨A,sub z zw A a⟩ ⟨D,sub z zw D b⟩ a b

end PolyHex.Prescribed.Unnumbered.Lift.Across
