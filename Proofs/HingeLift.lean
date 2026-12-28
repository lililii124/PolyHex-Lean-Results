import HingeAscent

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

theorem facet_iff_vertex (m : Mesh K B C) (cv : Convex ℝ K) (c : Coefficients C) :
    FacetSystem B c ↔ VertexSystem B c :=
  ⟨fun p => p.global_system m cv,fun p => p.neighbors m⟩

theorem facet_iff_lift (m : Mesh K B C) (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) :
    (∃ h, RegularLift K C h) ↔ ∃ c : Coefficients C, FacetSystem B c := by
  rw [vertex_iff m d s cv]
  exact exists_congr (fun c => (facet_iff_vertex m cv c).symm)

theorem warped_facets :
    ∃ C, Mesh Warp.solid Warp.skin C ∧ C.card ≤ 7711360 ∧ RationalMesh C ∧
      ((∃ h, RegularLift Warp.solid C h) ↔ ∃ c : Coefficients C, FacetSystem Warp.skin c) := by
  obtain ⟨C,m,b,r⟩ := Warp.example_mesh
  exact ⟨C,m,b,r,facet_iff_lift m Warp.domain Warp.surface Warp.cv⟩

end PolyHex.Prescribed.Unnumbered.Lift
