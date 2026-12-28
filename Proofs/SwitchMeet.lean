import SwitchCells

namespace PolyHex.Prescribed.Unnumbered.Switch
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (δ : Fin F → Bool)

theorem contact (a b : Key p) :
    IsExtreme ℝ (Tet (verts p δ a)) (Tet (verts p δ a) ∩ Tet (verts p δ b)) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy w hw line
  have aa := sub p δ a
  have bb := sub p δ b
  have cross := (p.meet (owner p a) (owner p b)).2 (aa hx) (aa hy)
    ⟨aa hw.1,bb hw.2⟩ line
  rcases b with ⟨f,c⟩|j
  · rw [cone] at hw ⊢
    have one : ∃ d, x ∈ peak (z f) (Q.triangle δ (f,d)) ∧
        y ∈ peak (z f) (Q.triangle δ (f,d)) := by
      by_cases eq : Sum.inl f = owner p a
      · rcases a with ⟨g,d⟩|i
        · have e : f = g := Sum.inl.inj eq
          subst g
          rw [cone] at hx hy
          exact ⟨d,hx,hy⟩
        cases eq
      obtain ⟨d,u⟩ := shared p δ f (owner p a) eq
      exact ⟨d,u ⟨cross.1.2,aa hx⟩,u ⟨cross.2.2,aa hy⟩⟩
    obtain ⟨d,h,k⟩ := one
    have l := (local_contact p δ f d c).2 h k
      ⟨(convex_convexHull ℝ _).openSegment_subset h k line,hw.2⟩ line
    exact ⟨⟨hx,l.1.2⟩,hy,l.2.2⟩
  exact ⟨⟨hx,cross.1.2⟩,hy,cross.2.2⟩

theorem base_face (f : Fin F) (c : Bool) :
    IsExtreme ℝ (Tet (verts p δ (.inl (f,c)))) (Q.triangle δ (f,c)) := by
  have u : Q.triangle δ (f,c) = convexHull ℝ (range (halfTriple (Q.quad f) (δ f) c)) :=
    (half_hull _ _ _).symm
  rw [cone,u]
  exact (PyramidFaces.base_facet (rays_full p δ f c)).1.2.2.2

theorem trace (a : Key p) (j : Fin F × Bool) :
    IsExtreme ℝ (Tet (verts p δ a)) (Tet (verts p δ a) ∩ Q.triangle δ j) := by
  have base := base_face p δ j.1 j.2
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy w hw line
  have cross := (contact p δ a (.inl j)).2 hx hy ⟨hw.1,base.1 hw.2⟩ line
  have hits := base.2 cross.1.2 cross.2.2 hw.2 line
  exact ⟨⟨hx,hits.1⟩,hy,hits.2⟩

end PolyHex.Prescribed.Unnumbered.Switch
