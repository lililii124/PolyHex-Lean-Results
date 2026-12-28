import BandClosure
import Bicuboid
import SubdividedCube

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

/-- The second construction works for the entire strict-kernel class. Its exact
cell count concerns this construction, not a lower bound for other meshes. -/
theorem strict_kernel_count (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (ev : B.card % 2 = 0) :
    ∃ C : Finset (Set X), Mesh K B C ∧ C.card = 16108 * B.card := by
  obtain ⟨q,Q,L⟩ := s.grid
  obtain ⟨p⟩ := Pairing.plan d ker Q ev
  obtain ⟨D⟩ := p.charts d
  obtain ⟨M,m⟩ := Pairing.Plan.assembled D d
  obtain ⟨C,h,count,_⟩ := L.erase M.lattice
  exact ⟨C,h,count.trans (m.trans (by omega))⟩

theorem strict_kernel_reduced_bound (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (ev : B.card % 2 = 0) :
    ∃ C : Finset (Set X), Mesh K B C ∧ C.card ≤ 16108 * B.card := by
  obtain ⟨C,h,c⟩ := strict_kernel_count d s ker ev
  exact ⟨C,h,c.le⟩

theorem strict_kernel_target : StrictKernelTarget :=
  fun _ _ d s ker ev => strict_kernel_reduced_bound d s ker ev

theorem bicuboid_reduced_bound (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (shape : Bicuboid B) : ∃ C, Mesh K B C ∧ C.card ≤ 161080 :=
  bicuboid_bound_of_reduction strict_kernel_target d s cv shape

theorem cube40_reduced_bound : CubeLimit 644320 := cube40_of_reduction strict_kernel_target

end PolyHex.Prescribed.Unnumbered
