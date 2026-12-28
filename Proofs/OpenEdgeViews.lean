import InwardCone
import ConvexOffCorners
import LocalExceptions

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}


structure Seats (K : Set X) (u : X) (W : Set X) : Prop where
  side : u ∈ frontier K
  op : IsOpen W
  ne : W.Nonempty
  near : ∃ V : Set X, IsOpen V ∧ u ∈ V ∧
    ∀ z ∈ V ∩ K, ∀ w ∈ W, segment ℝ z w ⊆ K

namespace Seats
variable {u w : X} {W : Set X}

theorem inside (h : Seats K u W) (d : Domain K) : W ⊆ interior K := by
  obtain ⟨_,_,n,k⟩ := h.near
  exact interior_maximal (fun z hz =>
    k u ⟨n,d.compact.isClosed.frontier_subset h.side⟩ z hz (right_mem_segment _ _ _)) h.op

theorem exclude (h : Seats K u W) (d : Domain K) (m : w ∈ W)
    {A : Set (X →ₗ[ℝ] ℝ)} (a : Patch K U p A)
    (strip : segment ℝ p u ⊆ U) (eq : ∀ L ∈ A, L p = L u) :
    p ∉ blocked K w := by
  rintro ⟨n,y,cy,e,sub⟩
  have dif : w ≠ p := fun f => n (f ▸ interior_local (h.inside d m))
  have dif' : y ≠ p := fun f => n (f ▸ interior_local cy)
  obtain ⟨r,s,hr,hs,b,c⟩ := mem_openSegment_of_ne_left_right dif dif' e
  obtain ⟨V,o,i,see⟩ := h.near
  obtain ⟨t,⟨ht,ts⟩,near,leg,f⟩ :=
    move_forward (w:=w) a strip eq o i (div_pos hr hs)
  have hit := (same d a f leg).mp (sub (forward_step hs b c ht ts))
  exact forbidden h.op m h.side ht (see _ ⟨near,hit⟩)

end Seats

variable {F q : ℕ} {Q : Grid K F q}

theorem actual_edge (Q : Grid K F q) (j : Fin q) (l : Lists Q B) :
    Edge B {(Q.edges j).1,(Q.edges j).2} :=
  (l.edges _).mpr (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem edge_skin {a : Fin q} (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2) :
    p ∈ frontier K := by
  obtain ⟨i,_,m⟩ := Q.side a
  exact (Q.skin _).mpr ⟨i,m.1 (openSegment_subset_segment ℝ _ _ op)⟩

theorem seats_at (d : Domain K) {a : Fin q} (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2) :
    ∃ W, Seats K p W := by
  have fr := edge_skin op
  have lk : LocalKernel K p := by
    obtain ⟨_,t,_⟩ := initial d Q (fun _ => false)
    obtain ⟨_,s,_,_,_,center,_⟩ := t.insert_at p
    obtain ⟨j,hj⟩ := (s.cover p).mp (d.compact.isClosed.frontier_subset fr)
    exact s.local_kernel d ⟨j,0,center j hj,fr,no_corner op⟩
  obtain ⟨V,W,v,i,o,k,g⟩ := lk
  exact ⟨W,fr,o,Nonempty.of_closure ⟨p,k⟩,V,v,i,g⟩

theorem unblocked {a : Fin q} (d : Domain K)
    (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2)
    {u w : X} {W : Set X} (other : u ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2)
    (h : Seats K u W) (m : w ∈ W) : p ∉ blocked K w := by
  obtain ⟨U,A,g,axis,area⟩ := along op
  refine h.exclude d m g (((convex_openSegment _ _).segment_subset op other).trans area) ?_
  intro L b
  have fixed {z} (z' : z ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2) :
      L z = L (Q.edges a).1 := by
    obtain ⟨i,j,_,_,s,rfl⟩ := z'
    rw [map_add,map_smul,map_smul,axis L b,← add_smul,s,one_smul]
  exact (fixed op).trans (fixed other).symm

end PolyHex.Prescribed.Unnumbered.Unbent
