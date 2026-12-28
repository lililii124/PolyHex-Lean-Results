import HingeLift
import FacetMultiplicity

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

namespace Across
open FacetGeometry QuadWedge

abbrev Joint (C : Finset (Set X)) :=
  {a : ↥C × ↥C // Facet a.1.val (a.1.val ∩ a.2.val)}

theorem bound (m : Mesh K B C) : Nat.card (Joint C) ≤ 6 * C.card := by
  classical
  choose H e using fun A : ↥C =>
    (hexCell_iff_unitCube A.val).mpr ⟨m.compact _ A.property,m.convex _ A.property,m.cube _ A.property⟩
  let M : Cubical.Mesh K ↥C := {
    cell := H
    cover := fun x => by
      simp_rw [e]
      rw [m.cover]
      exact ⟨fun ⟨A,h,u⟩ => ⟨⟨A,h⟩,u⟩,fun ⟨A,h⟩ => ⟨_,A.property,h⟩⟩
    meet := fun A D => by rw [e,e]; exact m.meet _ A.property _ D.property }
  have reg : Regular M := by
    refine ⟨fun A => (H A).interior_nonempty,?_⟩
    intro A D eq
    exact Subtype.ext ((e A).symm.trans (eq.trans (e D)))
  have get (a : Joint C) : ∃ i, HexSupport.sideBody (H a.val.1).corner i =
      a.val.1.val ∩ a.val.2.val :=
    ((H a.val.1).facet_iff _).mp (by rw [e]; exact a.property)
  choose f face using get
  let key := fun a : Joint C => (a.val.1,f a)
  have inj : Function.Injective key := by
    rintro ⟨⟨A,D⟩,ad⟩ ⟨⟨J,G⟩,jg⟩ eq
    have same : A = J := congrArg Prod.fst eq
    subst J
    have h : A.val ∩ D.val = A.val ∩ G.val := (face ⟨(A,D),ad⟩).symm.trans
      ((congrArg (HexSupport.sideBody (H A).corner) (congrArg Prod.snd eq)).trans
        (face ⟨(A,G),jg⟩))
    obtain ⟨P⟩ := (H A).exists_planes
    let g := P.quad (f ⟨(A,D),ad⟩)
    have ge : g.body = A.val ∩ D.val := face ⟨(A,D),ad⟩
    obtain ⟨z,u,v⟩ := g.diagonals
    have gz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 u
    obtain ⟨L,nz,_,pos,neg⟩ := wedge g z u v
    have dif : A ≠ D := fun h => ad.1.2.1 (by change A.val ∩ D.val = A.val; rw [← h,inter_self])
    have dif' : A ≠ G := fun h => jg.1.2.1 (by change A.val ∩ G.val = A.val; rw [← h,inter_self])
    have same := neighbor_unique reg nz pos neg gz
      ((ge.subset.trans inter_subset_left).trans (e A).symm.subset)
      ((ge.subset.trans inter_subset_right).trans (e D).symm.subset)
      (((ge.trans h).subset.trans inter_subset_right).trans (e G).symm.subset) dif dif'
    exact Subtype.ext (Prod.ext rfl same)
  simpa only [Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin,
    Nat.mul_comm] using Nat.card_le_card_of_injective key inj
end Across

end PolyHex.Prescribed.Unnumbered.Lift
