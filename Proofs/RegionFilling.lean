import RouteTransfer

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem necessary (c : IsCompact K) (s : Surface K B) {C} (m : Mesh K B C) : Cycles K B := by
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨L,_⟩ := h.index m
  obtain ⟨M,_⟩ := L.complete
  exact h.cycles.mpr (Q.conditions_iff_unordered.mp (M.necessary c))

namespace Puncturable
variable (d : Puncturable K) (s : Surface K B)
include d s

theorem from_color (even : B.card % 2 = 0) (h : ∃ c, EdgeColor B c) : Cycles K B := by
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨c,r⟩ := h
  apply l.cycles.mpr
  apply Q.conditions_iff_unordered.mp
  refine (WeakProof.conditions_iff_marks d Q).mpr ⟨even,coloring_extension ⟨c,fun j => ?_⟩⟩
  apply r
  exact (l.edges _).mpr (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩)

theorem bounded (p : Cycles K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
      (RationalSurface B → RationalMesh C) := by
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨n,t,_,b⟩ := d.compare Q (fun _ => false)
  obtain ⟨M,num,rat⟩ := d.construct (Q.conditions_iff_unordered.mpr (l.cycles.mp p)) t
  obtain ⟨C,m,eq,r,_⟩ := l.erase M.lattice
  exact ⟨C,m,(eq.le.trans num).trans ((Nat.mul_le_mul_left _ b).trans_eq
    (Nat.mul_assoc _ _ _).symm),fun a => r.mpr (M.lattice_rational.mpr (rat (l.rational.mp a)))⟩

theorem mesh_iff : (∃ C, Mesh K B C) ↔ Cycles K B := by
  constructor
  · rintro ⟨C,m⟩
    exact necessary d.compact s m
  intro h
  obtain ⟨C,m,_⟩ := d.bounded s h
  exact ⟨C,m⟩

end Puncturable
end PolyHex.Prescribed.Unnumbered.PL
