import SharedPlane
import CliqueContacts

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

abbrev Neighbors (A D : ↥C) : Prop := Facet A.val (A.val ∩ D.val)

def Triple (A D U : ↥C) : Prop := ∃ x, x ∈ A.val ∧ x ∈ D.val ∧ x ∈ U.val

def Hub (A : ↥C) := ∀ D : ↥C, A ≠ D → Neighbors A D

/-- All remaining cells meet both distinguished cells by facets, and
each meets at least one other remaining cell by a facet. -/
structure DoubleHub (A D : ↥C) : Prop where
  ne : A ≠ D
  left : Hub A
  right : Hub D
  around : ∀ U : ↥C, U ≠ A → U ≠ D → ∃ V : ↥C, V ≠ A ∧ V ≠ D ∧ Neighbors U V

theorem different (s : Surface K B) (m : Mesh K B C) {A D U : ↥C}
    (a : Neighbors A D) (b : Neighbors A U)
    (eq : A.val ∩ D.val = A.val ∩ U.val) : D = U := by
  obtain ⟨q,Q,l⟩ := s.grid
  obtain ⟨T,_,onto⟩ := l.index m
  obtain ⟨G,r⟩ := T.geometric
  obtain ⟨i,x⟩ := (onto _).mp A.property
  obtain ⟨j,y⟩ := (onto _).mp D.property
  obtain ⟨k,z⟩ := (onto _).mp U.property
  have ij : i ≠ j := fun h => distinct a (Subtype.ext
    (x.symm.trans ((congrArg T.body h).trans y)))
  have ik : i ≠ k := fun h => distinct b (Subtype.ext
    (x.symm.trans ((congrArg T.body h).trans z)))
  have e := Incidences.neighbor_inj G ij ik
    (by simp only [Incidences.part,r,x,y]; exact a)
    (by simp only [Incidences.part,r,x,y,z]; exact eq)
  exact Subtype.ext (y.symm.trans ((congrArg T.body e).trans z))

theorem away (s : Surface K B) (m : Mesh K B C) {A D U : ↥C}
    (a : Neighbors A D) (b : Neighbors A U) (ne : D ≠ U) :
    ∃ x ∈ A.val ∩ D.val, x ∉ U.val := by
  by_contra! n
  have inc : A.val ∩ D.val ⊆ A.val ∩ U.val := fun x h => ⟨h.1,n x h⟩
  exact ne (different s m a b (a.2 _ b.1 inc))

open HexSupport CubeExample

theorem facets (m : Mesh K B C) (A : ↥C) :
    ∃ p : Corner → X, Nonempty (Planes p) ∧ ∀ D : ↥C, Neighbors A D →
      ∃ f, sideBody p f = A.val ∩ D.val := by
  obtain ⟨H,r⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ A.property,m.convex _ A.property,m.cube _ A.property⟩
  refine ⟨H.corner,H.exists_planes,fun D h => (H.facet_iff _).mp ?_⟩
  rw [r]
  exact h

theorem hit_axis {A D U : ↥C} {p : Corner → X} (P : Planes p) {f g}
    (a : sideBody p f = A.val ∩ D.val) (b : sideBody p g = A.val ∩ U.val)
    (n : f ≠ g) : Triple A D U ↔ axis f ≠ axis g := by
  constructor
  · rintro ⟨x,u,v,w⟩ e
    obtain ⟨t,h,k⟩ := Incidences.common_corner P (a.symm.subset ⟨u,v⟩)
      (b.symm.subset ⟨u,w⟩)
    exact n (Incidences.one_axis f g e t h k)
  intro e
  obtain ⟨t,h,k⟩ := Incidences.two_axes _ _ e
  have u := a.subset ((P.side_iff f t).mpr h)
  exact ⟨_,u.1,u.2,(b.subset ((P.side_iff g t).mpr k)).2⟩

end PolyHex.Prescribed.Unnumbered.Lift.Across
