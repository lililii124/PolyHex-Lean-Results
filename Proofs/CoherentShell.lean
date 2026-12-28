import CoherentWalls
import SchlegelEquivalence

namespace PolyHex.Prescribed.Unnumbered.Lift.Coherent
open Set Cubical BoundaryQuads Filter Topology
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}
variable (m : Mesh K B C) (r : Coherent K C h) (neg : ∀ x ∈ K, h x < 0)

abbrev Label (B : Finset Tuple) (C : Finset (Set X)) := ↥C ⊕ ↥B

def panel (h : X → ℝ) : Label B C → Set Y
  | .inl A => graph h A.val
  | .inr v => slab (body v.val) h

variable (a : Admissible K B)
include m r neg a

theorem panel_face (i : Label B C) :
    Proper4 (slab K h) (panel h i) ∧
      Nonempty (Poset4 (panel h i) ≃o FacePoset CubeExample.cube) := by
  cases i with
  | inl A => exact free_bottom_proper m r neg A.property
  | inr v =>
    have f := (a.2.2.2.2 _).mpr ⟨v.val,v.property,rfl⟩
    exact ⟨wall_proper neg f (free_slab_cv r),wall_cube m r neg a.2.1 v.property⟩

theorem major {T} (sf : Proper4 (slab K h) T) :
    T ⊆ top K ∨ ∃ i : Label B C, T ⊆ panel h i := by
  let patch : Option (Label B C) → Set Y := fun i => i.elim (top K) (panel h)
  have ex (i) : IsExtreme ℝ (slab K h) (patch i) := by
    cases i with
    | none => exact (free_top_proper r neg a.1).2.2.2
    | some j => exact (panel_face m r neg a j).1.2.2.2
  suffices ∃ i, T ⊆ patch i by
    obtain ⟨i,e⟩ := this
    cases i with
    | none => exact Or.inl e
    | some j => exact Or.inr ⟨j,e⟩
  apply finite_faces sf patch ex
  rintro ⟨x,t⟩ hit
  have base : x ∈ K ∧ h x ≤ t ∧ t ≤ 0 := sf.2.2.2.1 hit
  rcases base.2.2.eq_or_lt with e|lt
  · exact ⟨none,mem_graph.mpr ⟨base.1,e⟩⟩
  rcases base.2.1.eq_or_lt with e|gt
  · obtain ⟨A,i,xa⟩ := (m.cover x).mp base.1
    exact ⟨some (.inl ⟨A,i⟩),mem_graph.mpr ⟨xa,e.symm⟩⟩
  by_cases inside : x ∈ interior K
  · exact (sf.2.1 (extreme_full sf.2.2.2 (free_slab_open r inside gt lt) hit)).elim
  obtain ⟨v,j,xv⟩ := (a.2.1.skin x).mp ⟨subset_closure base.1,inside⟩
  exact ⟨some (.inr ⟨v,j⟩),xv,base.2⟩

theorem cap : Facet4 (slab K h) (top K) := by
  refine ⟨free_top_proper r neg a.1,fun T p sub => ?_⟩
  rcases major m r neg a p with e|⟨i,e⟩
  · exact Subset.antisymm sub e
  obtain ⟨x,hx⟩ := interior_point a.1
  have hit : (x,0) ∈ panel h i := e (sub ⟨x,interior_subset hx,rfl⟩)
  cases i with
  | inl A => exact ((neg x (interior_subset hx)).ne' (mem_graph.mp hit).2).elim
  | inr v =>
    have f := (a.2.2.2.2 _).mpr ⟨v.val,v.property,rfl⟩
    exact (f.1.2.1 (FacetGeometry.extreme_interior f.1.2.2.2 hx hit.1)).elim

theorem listed (S : View.Side K (slab K h)) : ∃ i : Label B C, S.val = panel h i := by
  rcases major m r neg a S.property.1.1 with e|⟨i,e⟩
  · exact (S.property.2 (S.property.1.2 _ (free_top_proper r neg a.1) e)).elim
  exact ⟨i,S.property.1.2 _ (panel_face m r neg a i).1 e⟩

theorem solid : Almost K (slab K h) := by
  refine ⟨free_poly m r neg a.1,cap m r neg a,fun S f ne => ?_⟩
  obtain ⟨i,e⟩ := listed m r neg a ⟨S,f,ne⟩
  change S = panel h i at e
  rw [e]
  exact (panel_face m r neg a i).2

end PolyHex.Prescribed.Unnumbered.Lift.Coherent
