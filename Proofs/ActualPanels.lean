import SchlegelEquivalence
import WarpedExample

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {P : Set X} {B : Finset Tuple} {F q : ℕ} {G : Grid P F q}

/-- No outer patch is a planar subdivision of a larger supporting section. -/
theorem exact_supports (d : Domain P) (l : Lists G B)
    (ex : ∀ i, IsExtreme ℝ P (G.quad i).body) : TrueFacets P B := by
  have proper (i) : ProperFace P (G.quad i).body := by
    refine ⟨⟨_,((G.quad i).corners 0).1⟩,?_,(G.quad i).convex,ex i⟩
    intro e
    obtain ⟨x,hx⟩ := interior_point d
    exact ((G.skin x).mpr ⟨i,e.symm.subset (interior_subset hx)⟩).2 hx
  have major {S} (s : ProperFace P S) : ∃ i, S ⊆ (G.quad i).body := by
    have pos : Proper4 (top P) (top S) := by
      refine ⟨s.1.image _,?_,graph_face zero_aff s.2.2.1 s.2.2.2⟩
      intro e
      apply s.2.1
      exact Subset.antisymm s.2.2.2.1 (fun x hx =>
        (View.base_mem x).mp (e.symm.subset ((View.base_mem x).mpr hx)))
    have cover : ∀ z ∈ top S, ∃ i, z ∈ top (G.quad i).body := by
      rintro _ ⟨x,m,rfl⟩
      have f : x ∈ frontier P :=
        ⟨subset_closure (s.2.2.2.1 m),fun h =>
          s.2.1 (FacetGeometry.extreme_interior s.2.2.2 h m)⟩
      obtain ⟨i,g⟩ := (G.skin x).mp f
      exact ⟨i,x,g,rfl⟩
    obtain ⟨i,k⟩ := finite_faces pos (fun i => top (G.quad i).body)
      (fun i => (graph_face zero_aff (G.quad i).convex (ex i)).2) cover
    exact ⟨i,fun x hx => (View.base_mem x).mp (k ((View.base_mem x).mpr hx))⟩
  intro S
  rw [l.match_face]
  constructor
  · intro g
    obtain ⟨i,t⟩ := major g.1
    exact ⟨i,g.2 _ (proper i) t⟩
  · rintro ⟨i,rfl⟩
    refine ⟨proper i,fun T f h => ?_⟩
    obtain ⟨j,u⟩ := major f
    have eq := Quad.rigid ((ex i).mono (ex j).1 (h.trans u))
    exact Subset.antisymm h (u.trans eq.symm.subset)

theorem true_facets_of_extreme (d : Domain P) (s : Surface P B)
    (ex : ∀ v ∈ B, IsExtreme ℝ P (body v)) : TrueFacets P B := by
  obtain ⟨_,G,l⟩ := s.grid
  exact exact_supports d l (fun i => ex _ (l.all i))

theorem warped_admissible : Admissible Warp.solid Warp.skin := by
  have b : Bicuboid Warp.skin := ⟨Warp.v,Warp.list⟩
  refine ⟨Warp.domain,Warp.surface,Warp.cv,by rw [bicuboid_card b],
    true_facets_of_extreme Warp.domain Warp.surface ?_⟩
  intro v m
  obtain ⟨i,rfl⟩ := (Warp.mem_skin v).mp m
  rw [Warp.section_eq]
  exact PlaneCut.cell_extreme Warp.L Warp.rhs (fun _ => true) _

end PolyHex.Prescribed.Unnumbered.Lift
