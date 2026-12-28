import SphereCycles
import SubdividedCube
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sphere_surface_cycles (d : Domain K) (s : Surface K B)
    (homeo : Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)))
    (even : B.card % 2 = 0) : Cycles K B := by
  obtain ⟨e⟩ := homeo
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨c,edge⟩ := sphere_exact d Q e (fun _ => true) (fun _ => rfl)
  apply cycles_of_even_bipartite d s even
  refine ⟨c,fun x y hxy => ?_⟩
  obtain ⟨j,hj⟩ := (h.joins _ _).mp hxy
  have diff := (by decide : ∀ a b : Bool, Parity.addBit a b = true → a ≠ b) _ _ (edge j)
  rcases hj with eq|eq
  · rw [eq] at diff
    exact diff
  · rw [eq] at diff
    exact Ne.symm diff

theorem sphere_surface_fill (d : Domain K) (s : Surface K B)
    (homeo : Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)))
    (even : B.card % 2 = 0) :
    ∃ C : Finset (Set X), Mesh K B C :=
  (mesh_iff_cycles d s).mpr (sphere_surface_cycles d s homeo even)

theorem kernel_even_bound (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card ∧ (RationalSurface B → RationalMesh C) :=
  kernel_size_of_cycles d s ker (sphere_surface_cycles d s (Radial.kernel_sphere d ker) even)

theorem convex40_uniform (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (even : B.card % 2 = 0) (small : B.card ≤ 40) :
    ∃ C, Mesh K B C ∧ C.card ≤ 30845440 := by
  obtain ⟨C,m,b,_⟩ := kernel_even_bound d s (convex_kernel d cv) even
  exact ⟨C,m,b.trans (Nat.mul_le_mul_left 771136 small)⟩

theorem cube40_uniform (B : Finset Tuple) (s : Surface CubeExample.cube B)
    (even : B.card % 2 = 0) (small : B.card ≤ 40) :
    ∃ C : Finset (Set X), Mesh CubeExample.cube B C ∧ C.card ≤ 30845440 :=
  convex40_uniform CubeExample.domain s CubeExample.cube_convex even small

theorem cube40_example : ∃ B, Cube40 B ∧ RationalSurface B ∧ B.card = 6 := by
  obtain ⟨B,h⟩ := lists_exist CubeExample.grid
  exact ⟨B,⟨h.surface,by rw [h.card],by rw [h.card]; decide⟩,
    h.rational.mpr CubeExample.prescribed_instance.2.2.1,h.card⟩
end PolyHex.Prescribed.Unnumbered
