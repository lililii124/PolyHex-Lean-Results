import ProjectedSkin

namespace PolyHex.Prescribed.Unnumbered.Lift.View.Sight
open Set Cubical
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}
variable {D : Diagram P B Q} (s : Sight D) (i : Side P Q)

theorem regions_finite : (range s.region).Finite := by
  letI := D.sides_finite
  exact finite_range _

noncomputable def cells := s.regions_finite.toFinset

theorem lists (A) : A ∈ s.cells ↔ ∃ j, s.region j = A :=
  s.regions_finite.mem_toFinset

theorem mesh : Mesh P B s.cells := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro A h
    obtain ⟨j,rfl⟩ := (s.lists A).mp h
    exact s.compact j
  · intro A h
    obtain ⟨j,rfl⟩ := (s.lists A).mp h
    exact s.convex j
  · intro A h
    obtain ⟨j,rfl⟩ := (s.lists A).mp h
    exact s.cube j
  · intro x
    constructor
    · intro h
      obtain ⟨j,v⟩ := s.covers x h
      exact ⟨_,(s.lists _).mpr ⟨j,rfl⟩,v⟩
    · rintro ⟨A,a,m⟩
      obtain ⟨j,rfl⟩ := (s.lists A).mp a
      exact m.1
  · intro A a T t
    obtain ⟨j,rfl⟩ := (s.lists A).mp a
    obtain ⟨k,rfl⟩ := (s.lists T).mp t
    exact s.meet j k
  · intro S
    constructor
    · rintro ⟨⟨A,a,h⟩,bd⟩
      obtain ⟨j,rfl⟩ := (s.lists A).mp a
      exact s.from_boundary j h bd
    · intro p
      obtain ⟨⟨j,f⟩,a⟩ := s.prescribed p
      exact ⟨⟨_,(s.lists _).mpr ⟨j,rfl⟩,f⟩,a⟩

theorem scale_aff : Aff (fun x => s.score i x - 1) := by
  refine ⟨(s.score_aff i).1.sub continuous_const,?_⟩
  intro x y a b h
  dsimp only
  rw [(s.score_aff i).2 _ _ _ _ h]
  linarith only [h]

theorem certificate : ∃ c : Coefficients s.cells, VertexSystem B c := by
  choose j v using fun A : ↥s.cells => (s.lists A.val).mp A.property
  choose L b r using fun A => affine_row (s.scale_aff (j A))
  let c : Coefficients s.cells := ⟨L,b⟩
  have ev (A x) : c.eval A x = s.score (j A) x - 1 := (r A x).symm
  have loc (A : ↥s.cells) {x} (m : x ∈ A.val) : x ∈ s.region (j A) := (v A).symm.subset m
  refine ⟨c,?_,?_,?_⟩
  · intro A T x hx
    rw [ev,ev]
    exact sub_le_sub_right ((loc T hx.1).2 (j A)) _
  · intro A T x hx out
    rw [ev,ev]
    apply sub_lt_sub_right
    have h := loc T hx.1
    refine lt_of_not_ge fun ge => out ((v A).subset ⟨h.1,fun k => ?_⟩)
    exact (h.2 k).trans ge
  · intro u hu k A h
    rw [ev]
    apply sub_eq_zero.mpr
    exact s.at_edge (loc A h) ((D.input.2.1.skin _).mpr
      ⟨u,hu,subset_convexHull _ _ (mem_range_self _)⟩)

theorem regular : ∃ h, RegularLift P s.cells h :=
  (vertex_iff s.mesh D.input.1 D.input.2.1 D.input.2.2.1).mpr s.certificate

end PolyHex.Prescribed.Unnumbered.Lift.View.Sight
