import StraightFaces
import ProjectionRegion

namespace PolyHex.Prescribed.Unnumbered.Lift.View.Sight
open Set Cubical
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}
variable {D : Diagram P B Q} (s : Sight D) (i : Side P Q)

theorem forward : Straight i.val (top (s.region i)) (D.roof.project s.v) := by
  refine ⟨i.property.1.1.2.2.1,s.onto_base i,?_⟩
  intro x hx y hy z h
  exact D.roof.preserves s.v (zero_lt_one.trans_le (s.front i hx).1)
    (zero_lt_one.trans_le (s.front i hy).1) h

theorem backward : Straight (top (s.region i)) i.val ((D.cut i).project s.v) := by
  refine ⟨graph_cv zero_aff (s.convex i),s.onto_wall i,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z h
  exact (D.cut i).preserves s.v (s.active hx) (s.active hy) h

theorem cube : Nonempty (FacePoset (s.region i) ≃o FacePoset CubeExample.cube) := by
  obtain ⟨c⟩ := D.poly.2.2 i.val i.property.1 i.property.2
  have f (y) (hy : y ∈ i.val) : (D.cut i).project s.v (D.roof.project s.v y) = y :=
    D.roof.inverse (D.cut i) s.v (s.front i hy).2.1 (zero_lt_one.trans_le (s.front i hy).1)
  have b : ∀ y ∈ top (s.region i), D.roof.project s.v ((D.cut i).project s.v y) = y := by
    rintro _ ⟨x,hx,rfl⟩
    exact (D.cut i).inverse D.roof s.v (s.constant x) (s.active hx)
  exact ⟨(graphIso zero_aff _).trans (((s.backward i).iso (s.forward i) b f).trans c)⟩

theorem cell : ∃ c : HexCell, c.body = s.region i :=
  (hexCell_iff_unitCube _).mpr ⟨s.compact i,s.convex i,s.cube i⟩

theorem full : (interior (s.region i)).Nonempty := by
  obtain ⟨c,e⟩ := s.cell i
  rw [← e]
  exact c.interior_nonempty

theorem quad {S} (m : Facet (s.region i) S) : ∃ g : Quad, S = g.body := by
  obtain ⟨c,e⟩ := s.cell i
  rw [← e] at m
  obtain ⟨j,f⟩ := (c.facet_iff S).mp m
  obtain ⟨p⟩ := c.exists_planes
  exact ⟨p.quad j,f.symm⟩

end PolyHex.Prescribed.Unnumbered.Lift.View.Sight
