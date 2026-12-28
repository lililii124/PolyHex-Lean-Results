import BoundarySpec

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem mesh_iff_cycles (d : Domain K) (s : Surface K B) :
    (∃ C : Finset (Set X), Mesh K B C) ↔ Cycles K B := by
  obtain ⟨_, Q, _⟩ := s.grid
  exact exists_iff ((domain_iff Q).mp d) s

theorem cycles_of_even_bipartite (d : Domain K) (s : Surface K B)
    (even : B.card % 2 = 0) (colored : ∃ c, EdgeColor B c) : Cycles K B := by
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨c,hc⟩ := colored
  apply h.cycles.mpr
  apply Q.conditions_iff_unordered.mp
  refine (conditions_iff_marks d Q).mpr ⟨even, coloring_extension ⟨c, fun j => ?_⟩⟩
  apply hc
  exact (h.edges _).mpr (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)

theorem mesh_of_even_bipartite (d : Domain K) (s : Surface K B)
    (even : B.card % 2 = 0) (colored : ∃ c, EdgeColor B c) :
    ∃ C, Mesh K B C :=
  (mesh_iff_cycles d s).mpr (cycles_of_even_bipartite d s even colored)

theorem kernel_tets (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (diag : Tuple → Bool) :
    ∃ T, Triangulation K B diag T ∧ T.card = 2 * B.card := by
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨t,_⟩ := start_kernel d ker Q (fun i => diag (Q.quad i).v)
  obtain ⟨d',T,tri,num,agree⟩ := h.triangulation t
  refine ⟨T,⟨tri.full,tri.distinct,tri.cover,tri.meet,fun S => ?_⟩,num⟩
  rw [tri.skin, h.halves, h.halves]
  simp only [agree]

theorem size_from_tets (d : Domain K) (s : Surface K B) (p : Cycles K B)
    {diag : Tuple → Bool} {T : Finset Tuple} (t : Triangulation K B diag T) :
    ∃ C, Mesh K B C ∧ C.card ≤ 385568 * T.card ∧ (RationalSurface B → RationalMesh C) := by
  obtain ⟨_,Q,_⟩ := s.grid
  exact bounded_joint ((domain_iff Q).mp d) s p t
end PolyHex.Prescribed.Unnumbered
