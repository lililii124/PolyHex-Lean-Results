import StrictKernelReduced
import PlanarJacobian
import ReflexHex

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem cube40_reduced (A : Finset Tuple) (a : Surface CubeExample.cube A)
    (even : A.card % 2 = 0) (small : A.card ≤ 40) :
    ∃ C : Finset (Set X), Mesh CubeExample.cube A C ∧ C.card ≤ 644320 :=
  cube40_reduced_bound A a even small

theorem convex40_reduced (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (even : B.card % 2 = 0) (small : B.card ≤ 40) :
    ∃ C, Mesh K B C ∧ C.card ≤ 644320 := by
  obtain ⟨C,m,b⟩ := strict_kernel_reduced_bound d s (convex_kernel d cv) even
  exact ⟨C,m,b.trans (Nat.mul_le_mul_left 16108 small)⟩

theorem kernel_reflex_reduced (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card ≤ 16108 * (B.card + reflexCount K B ^ 2) := by
  obtain ⟨C,m,b⟩ := strict_kernel_reduced_bound d s ker even
  exact ⟨C,m,b.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩

theorem kernel_joint_instance (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card = 16108 * B.card ∧ ∃ r : ℝ, 0 < r ∧ SJ.Good C r := by
  obtain ⟨C,m,b⟩ := strict_kernel_count d s ker even
  exact ⟨C,m,b,mesh_positive m⟩

theorem regular_instance_reduced {η : ℝ} (a : SJ.Regular η K B) :
    ∃ C, Mesh K B C ∧ C.card = 16108 * B.card ∧ ∃ r : ℝ, 0 < r ∧ SJ.Good C r :=
  kernel_joint_instance a.1 a.2.1 (convex_kernel a.1 a.2.2.1) a.2.2.2.1

end PolyHex.Prescribed.Unnumbered
