import BoundaryTools
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem kernel_size_of_cycles (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (p : Cycles K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card ∧ (RationalSurface B → RationalMesh C) := by
  obtain ⟨T,t,num⟩ := kernel_tets d s ker (fun _ => false)
  obtain ⟨C,m,b,r⟩ := size_from_tets d s p t
  rw [num,← Nat.mul_assoc] at b
  exact ⟨C,m,b,r⟩

theorem convex_size_of_cycles (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (p : Cycles K B) : ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card := by
  obtain ⟨C,m,b,_⟩ := kernel_size_of_cycles d s (convex_kernel d cv) p
  exact ⟨C,m,b⟩

theorem convex_bound_if_feasible (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (feas : ∃ C, Mesh K B C) : ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card :=
  convex_size_of_cycles d s cv ((mesh_iff_cycles d s).mp feas)

theorem convex40_if_feasible (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (small : B.card ≤ 40) (feas : ∃ C, Mesh K B C) :
    ∃ C, Mesh K B C ∧ C.card ≤ 30845440 := by
  obtain ⟨C,m,b⟩ := convex_bound_if_feasible d s cv feas
  exact ⟨C,m,b.trans (Nat.mul_le_mul_left 771136 small)⟩

theorem cube_not_unbounded : ¬ CubeUnbounded := by
  intro h
  obtain ⟨B,⟨s,_,small⟩,feas,large⟩ := h 30845440
  obtain ⟨C,m,b⟩ := convex40_if_feasible CubeExample.domain s
    CubeExample.cube_convex small feas
  exact (Nat.not_lt_of_ge b) (large C m)

theorem cube40_of_reduction (h : StrictKernelTarget) : CubeLimit 644320 := by
  intro B s even small
  obtain ⟨C,m,b⟩ := h _ _ CubeExample.domain s
    (convex_kernel CubeExample.domain CubeExample.cube_convex) even
  exact ⟨C,m,b.trans (Nat.mul_le_mul_left 16108 small)⟩
end PolyHex.Prescribed.Unnumbered
