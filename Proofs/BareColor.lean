import BareSurface

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

open Parity

open scoped Classical in
theorem Sphere.rims (s : Sphere B) :
    ∃ q, ∃ Q : Grid (carrier B) B.card q, Lists Q B ∧
      ∀ T : Finset (Set X), (∀ u ∈ T, Edge B u) → Unordered.EvenDegrees T →
        ∃ faces : Fin B.card → Bool, ∀ j, dot (faceIncidence Q j) faces =
          decide (Q.edgePair j ∈ T) := by
  obtain ⟨_,Q,h⟩ := s.surface.grid
  obtain ⟨e⟩ := s.home
  exact ⟨_,Q,h,fun T sub even => compact_cycles (carrier_compact B) e T sub even Q h⟩

theorem Sphere.color (s : Sphere B) : ∃ c, EdgeColor B c := by
  obtain ⟨_,Q,h⟩ := s.surface.grid
  obtain ⟨e⟩ := s.home
  obtain ⟨c,edge⟩ := compact_exact (carrier_compact B) Q e (fun _ => true) (fun _ => rfl)
  refine ⟨c,fun x y hxy => ?_⟩
  obtain ⟨j,hj⟩ := (h.joins _ _).mp hxy
  have diff := (by decide : ∀ a b : Bool, addBit a b = true → a ≠ b) _ _ (edge j)
  rcases hj with eq|eq
  · rw [eq] at diff
    exact diff
  · rw [eq] at diff
    exact Ne.symm diff

theorem Sphere.for_region (s : Sphere B) (d : Domain K) (skin : frontier K = carrier B) :
    Surface K B ∧ ((∃ C, Mesh K B C) ↔ B.card % 2 = 0) := by
  have m : Surface K B := ⟨s.strict,s.meet,s.twice,fun x => by rw [skin]; rfl⟩
  refine ⟨m,?_⟩
  rw [mesh_iff_cycles d m]
  exact ⟨fun p => p.1,fun even => cycles_of_even_bipartite d m even s.color⟩

end PolyHex.Prescribed.Unnumbered.PL
