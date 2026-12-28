import BendSupport

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

open Warp (w)
set_option maxHeartbeats 2400000

theorem proper : ∀ (f g : Fin 10), f ≠ g → ∃ j i,
    src (w f j) i < lo g i ∨ hi g i < src (w f j) i := by decide

theorem escape (f g) (n : f ≠ g) : ¬ body (quad f) ⊆ body (quad g) := by
  obtain ⟨j,i,h⟩ := proper f g n
  intro sub
  have t := sub (subset_convexHull ℝ _ (mem_range_self j))
  rw [actual] at t
  have z : raw f j ∈ tile g := e.injective.mem_set_image.mp t
  have a : (lo g i : ℝ)/2 ≤ (src (w f j) i : ℝ)/2 := z.1 i
  have b : (src (w f j) i : ℝ)/2 ≤ (hi g i : ℝ)/2 := z.2 i
  rcases h with h|h
  · have c : (src (w f j) i : ℝ) < lo g i := Int.cast_lt.mpr h
    linarith
  have c : (hi g i : ℝ) < src (w f j) i := Int.cast_lt.mpr h
  linarith

theorem ends {f g} {x y z : X} (a : x ∈ body (quad f)) (b : y ∈ body (quad f))
    (c : z ∈ body (quad g)) (t : z ∈ openSegment ℝ x y) : x ∈ body (quad g) := by
  rw [actual] at a b c ⊢
  obtain ⟨u,m,rfl⟩ := a
  obtain ⟨v,n,rfl⟩ := b
  obtain ⟨s,p,_⟩ := linear_piece (halves f)
  rw [p m,p n,← image_openSegment] at t
  obtain ⟨r,k,rfl⟩ := t
  have inc : r ∈ tile f := (convex_Icc _ _).segment_subset m n (openSegment_subset_segment ℝ _ _ k)
  rw [← p inc] at c
  have r' := e.injective.mem_set_image.mp c
  obtain ⟨a,b,ha,hb,ab,rfl⟩ := k
  exact mem_image_of_mem e (locked m n ha hb ab r')

theorem contact (i j) (ne : i ≠ j) :
    Contact (quad i) (body (quad i) ∩ body (quad j)) := by
  obtain ⟨g,hg⟩ := (strict i).exists_quad
  have ex : IsExtreme ℝ (body (quad i)) (body (quad i) ∩ body (quad j)) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy z hz seg
    exact ⟨⟨hx,ends hx hy hz.2 seg⟩,
      ⟨hy,ends hy hx hz.2 (by rw [openSegment_symm]; exact seg)⟩⟩
  have no : ¬ body (quad i) ⊆ body (quad i) ∩ body (quad j) :=
    fun h => escape i j ne (h.trans inter_subset_right)
  rw [← hg] at ex no ⊢
  exact (contact_iff g ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))).mpr ⟨ex,no⟩

theorem numbered_inj : Function.Injective quad := by
  intro f g eq
  exact of_not_not (fun n => escape f g n (by rw [eq]))

end
end PolyHex.Prescribed.Unnumbered.Bend
