import ScalePatch
import ClearViews

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
open Cone (ray ray_continuous)
variable {K U : Set X} {A : Set (X →ₗ[ℝ] ℝ)} {p w : X}
  {F q : ℕ} {Q : Grid K F q}

theorem reverse_cont (p : X) (c : ℝ) : Continuous (fun w : X => ray p (p-w) c) :=
  continuous_const.add ((continuous_const.sub continuous_id).const_smul _)

/-- A single exterior sample inside a patch suffices. Every point
of the ray segment from the midpoint up to this sample must remain
inside the patch, which need not be a subset of the solid. -/
theorem beyond_iff (d : Domain K) (h : Patch K U p A) (u : p ∈ U) :
    Beyond K p w ↔ ∃ c : ℝ, 0 < c ∧ segment ℝ p (ray p (p-w) c) ⊆ U ∧
      ray p (p-w) c ∉ K := by
  refine ⟨?_,fun ⟨_,a,b,e⟩ => outside_prefix d h a b e⟩
  rintro ⟨ε,a,b⟩
  have o : IsOpen {t : ℝ | segment ℝ p (ray p (p-w) t) ⊆ U} :=
    family (f := fun _ => p) continuous_const (ray_continuous p (p-w)) h.1
  have z : 0 ∈ {t : ℝ | segment ℝ p (ray p (p-w) t) ⊆ U} := by
    simpa [ray,segment_same] using u
  obtain ⟨l,k,⟨left,v⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds z)
  obtain ⟨c,e,r⟩ := exists_between (lt_min v a)
  exact ⟨c,e,inc ⟨left.trans e,r.trans_le (min_le_left _ _)⟩,
    b c ⟨e,r.trans_le (min_le_right _ _)⟩⟩

theorem beyond_open (d : Domain K) (h : Patch K U p A) (u : p ∈ U) :
    IsOpen {w | Beyond K p w} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro w m
  obtain ⟨c,b,s,t⟩ := (beyond_iff d h u).mp m
  have o := (tube continuous_const (reverse_cont p c) h.1 (f := fun _ => p)).inter
    (d.compact.isClosed.isOpen_compl.preimage (reverse_cont p c))
  exact ⟨_,fun _ k => outside_prefix d h b k.1 k.2,o,s,t⟩

theorem middle_open (x y : X) : (1/2:ℝ) • (x+y) ∈ openSegment ℝ x y :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,(smul_add _ _ _).symm⟩

theorem exclude_by_exit (d : Domain K) {j : Fin q}
    (op : p ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2)
    {u} (second : u ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2)
    (m : w ∈ interior K) (away : Beyond K u w) : p ∉ blocked K w := by
  obtain ⟨V,S,h,axis,strip⟩ := along op
  have eq (L) (b : L ∈ S) : L p = L u := by
    have fixed {z} (z' : z ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2) :
        L z = L (Q.edges j).1 := by
      obtain ⟨i,k,_,_,s,rfl⟩ := z'
      rw [map_add,map_smul,map_smul,axis L b,← add_smul,s,one_smul]
    exact (fixed op).trans (fixed second).symm
  rintro ⟨n,y,cy,e,sub⟩
  have dif : w ≠ p := fun f => n (f ▸ interior_local m)
  have dy : y ≠ p := fun f => n (f ▸ interior_local cy)
  obtain ⟨r,s,hr,hs,b,c⟩ := mem_openSegment_of_ne_left_right dif dy e
  obtain ⟨ε,pos,out⟩ := away
  obtain ⟨t,⟨ht,ts⟩,_,leg,same_plane⟩ := move_forward (w:=w) h
    (((convex_openSegment _ _).segment_subset op second).trans strip) eq isOpen_univ
    (Set.mem_univ u) (lt_min (div_pos hr hs) pos)
  have hit := sub (forward_step hs b c ht (ts.trans_le (min_le_left _ _)))
  exact out t ⟨ht,ts.trans_le (min_le_right _ _)⟩ ((same d h same_plane leg).mp hit)

end PolyHex.Prescribed.Unnumbered.Unbent
