import RegionContact
import ProjectedCells

namespace PolyHex.Prescribed.Unnumbered.Lift.View.Sight
open Set Cubical BoundaryQuads
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}
variable {D : Diagram P B Q} (s : Sight D) (i : Side P Q)

theorem capture {A T : Set X} {g : Quad} (sub : g.body ⊆ A)
    (cv : Convex ℝ T) (ex : IsExtreme ℝ A T)
    {z} (hit : z ∈ T) (a : z ∈ openSegment ℝ (g.v 0) (g.v 2))
    (b : z ∈ openSegment ℝ (g.v 1) (g.v 3)) : g.body ⊆ T := by
  have m := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  have e : IsExtreme ℝ g.body (g.body ∩ T) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy u hu r
    have p := ex.2 (sub hx) (sub hy) hu.2 r
    exact ⟨⟨hx,p.1⟩,⟨hy,p.2⟩⟩
  exact (g.center_forces e (g.convex.inter cv) ⟨m,hit⟩ a b).trans inter_subset_right

theorem proper {S} (sub : S ⊆ s.region i) (bd : S ⊆ frontier P)
    (m : S.Nonempty) (cv : Convex ℝ S) (e : IsExtreme ℝ P S) :
    ProperFace (s.region i) S := by
  refine ⟨m,?_,cv,e.mono (s.within i) sub⟩
  intro eq
  obtain ⟨x,hx⟩ := s.full i
  exact (bd (eq.symm.subset (interior_subset hx))).2 (interior_mono (s.within i) hx)

theorem rim_proper (m : (s.rim i).Nonempty) : ProperFace (s.region i) (s.rim i) := by
  apply s.proper i _ _ m (s.rim_face i).1 (s.rim_face i).2
  · rw [s.rim_eq]
    exact inter_subset_left
  · rw [s.rim_eq]
    exact inter_subset_right

theorem from_boundary {S} (f : Facet (s.region i) S) (e : S ⊆ frontier P) :
    ∃ v ∈ B, S = body v := by
  have t : S ⊆ s.rim i := by
    rw [s.rim_eq]
    exact subset_inter f.1.2.2.2.1 e
  have eq := f.2 _ (s.rim_proper i (f.1.1.mono t)) t
  have ex : IsExtreme ℝ P S := eq.symm ▸ (s.rim_face i).2
  obtain ⟨g,rfl⟩ := s.quad i f
  obtain ⟨z,a,b⟩ := g.diagonals
  have h := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  obtain ⟨q,G,L⟩ := D.input.2.1.grid
  obtain ⟨k,m⟩ := (G.skin _).mp (e h)
  have v := (L.match_face _).mpr ⟨k,rfl⟩
  have fac := (D.input.2.2.2.2 _).mpr v
  have inc := capture ex.1 fac.1.2.2.1 fac.1.2.2.2 m a b
  exact (Quad.rigid (ex.mono fac.1.2.2.2.1 inc)).symm ▸ v

theorem whole {g : Quad} (f : ProperFace (s.region i) g.body) :
    Facet (s.region i) g.body := by
  obtain ⟨c,e⟩ := s.cell i
  have p : ∃ T, Facet (s.region i) T ∧ g.body ⊆ T := by
    rw [← e] at f ⊢
    exact FacetGeometry.larger_facet c f
  obtain ⟨T,t,u⟩ := p
  obtain ⟨v,rfl⟩ := s.quad i t
  rwa [Quad.rigid (f.2.2.2.mono t.1.2.2.2.1 u)]

theorem prescribed {S} (m : ∃ v ∈ B, S = body v) :
    (∃ j, Facet (s.region j) S) ∧ S ⊆ frontier P := by
  obtain ⟨q,G,L⟩ := D.input.2.1.grid
  obtain ⟨k,rfl⟩ := (L.match_face _).mp m
  let g := G.quad k
  have fac := (D.input.2.2.2.2 _).mpr m
  have edge : g.body ⊆ frontier P := fun x h => (G.skin x).mpr ⟨k,h⟩
  refine ⟨?_,edge⟩
  obtain ⟨z,a,b⟩ := g.diagonals
  have h := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  obtain ⟨j,p⟩ := s.covers z (fac.1.2.2.2.1 h)
  have hit : z ∈ s.rim j := (s.rim_eq j).symm.subset ⟨p,edge h⟩
  have sub := capture (g:=g) fac.1.2.2.2.1 (s.rim_face j).1 (s.rim_face j).2 hit a b
  have inc : g.body ⊆ s.region j := (sub.trans (s.rim_eq j).subset).trans inter_subset_left
  exact ⟨j,s.whole j (s.proper j inc edge fac.1.1 g.convex fac.1.2.2.2)⟩

end PolyHex.Prescribed.Unnumbered.Lift.View.Sight
