import ClearViews
import ZeroReflex

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem one_reflex_kernel (d : Domain K) (s : Surface K B) (small : reflexCount K B ≤ 1) :
    HasKernel K := by
  classical
  rcases Nat.eq_zero_or_pos (reflexCount K B) with z|p
  · exact convex_kernel d ((reflex_zero_iff_convex d s).mp z)
  have n : reflexCount K B = 1 := Nat.le_antisymm small p
  unfold reflexCount at n
  obtain ⟨e,t⟩ := Finset.card_eq_one.mp n
  have h : e ∈ (rawEdges B).filter (Reflex K) := by rw [t]; exact Finset.mem_singleton_self _
  have orig := (raw_edges_iff B _).mp (Finset.mem_filter.mp h).1
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨j,_,f⟩ := Finset.mem_map.mp ((l.edges e).mp orig)
  change ({(Q.edges j).1,(Q.edges j).2} : Set X) = e at f
  let u := (1/2:ℝ) • (Q.edges j).1 + (1/2:ℝ) • (Q.edges j).2
  have op : u ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2 :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  obtain ⟨W,v⟩ := Unbent.seats_at d op
  refine Unbent.kernel_of_clear d s v.op v.ne (v.inside d) ?_
  intro w hw x y b r
  have mem : ({x,y} : Set X) ∈ (rawEdges B).filter (Reflex K) :=
    Finset.mem_filter.mpr ⟨(raw_edges_iff _ _).mpr b,r⟩
  rw [t,Finset.mem_singleton] at mem
  exact Unbent.symmetric (f.trans mem.symm) ⟨u,op,W,v,hw⟩

theorem one_reflex_tets (d : Domain K) (s : Surface K B) (small : reflexCount K B ≤ 1)
    (δ : Tuple → Bool) : ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card :=
  kernel_tets d s (one_reflex_kernel d s small) δ

theorem one_reflex_hex (d : Domain K) (s : Surface K B) (small : reflexCount K B ≤ 1)
    (even : B.card % 2 = 0) : ∃ C, Mesh K B C ∧ C.card = 16108 * B.card :=
  strict_kernel_count d s (one_reflex_kernel d s small) even

end PolyHex.Prescribed.Unnumbered
