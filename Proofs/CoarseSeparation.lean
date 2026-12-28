import DetourPlacement

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Fan
variable (f : Fan Q)

theorem body_meet (d : Domain K) (i j) :
    IsExtreme ℝ (f.body i) (f.body i ∩ f.body j) := by
  rw [(f.total d).2.2]
  exact (Q.quad i).peak_lateral (f.full i)
    ((Q.quad i).convex.inter (Q.quad j).convex) (Q.meet i j)

theorem body_disjoint (d : Domain K) {i j} (ne : i ≠ j) :
    Disjoint (interior (f.body i)) (f.body j) := by
  refine disjoint_left.mpr fun x hx hy => ne (Q.unique ?_)
  have sub : f.body i ⊆ f.body j :=
    (FacetGeometry.extreme_interior (f.body_meet d i j) hx ⟨interior_subset hx,hy⟩).symm.subset.trans
      inter_subset_right
  have inc : (Q.quad i).body ⊆ (Q.quad j).body := by
    rw [← (f.total d).2.1,← (f.total d).2.1]
    exact inter_subset_inter sub Subset.rfl
  have rev := Q.meet j i
  rw [inter_eq_self_of_subset_right inc] at rev
  exact Quad.rigid rev

theorem tile_inj (i) : Function.Injective (f.tile i) := by
  have h := (f.local_peak i).side_not_base (mem_singleton i)
  intro u v
  cases u <;> cases v
  · exact fun _ => rfl
  · rename_i j
    rw [tile,tile,f.as_side]
    exact fun e => (h j e.symm.subset).elim
  · rename_i j
    rw [tile,tile,f.as_side]
    exact fun e => (h j e.subset).elim
  · rw [tile,tile,f.as_side,f.as_side]
    exact fun e => congrArg some ((f.local_peak i).side_injective (mem_singleton i) e)

theorem part_meet (i) {s} (hs : s ∈ interior (f.body i)) (u v) :
    IsExtreme ℝ (f.part i s u) (f.part i s u ∩ f.part i s v) := by
  have cv := (f.facet i u).1.2.2.1.inter (f.facet i v).1.2.2.1
  have ex := ((f.facet i u).1.2.2.2.inter (f.facet i v).1.2.2.2).mono
    (f.facet i u).1.2.2.2.1 inter_subset_left
  rw [(f.split i hs).2.2.1]
  have base : (Q.quad i).body ⊆ frontier (f.body i) := by
    rw [← f.skin]
    exact subset_iUnion (f.tile i) none
  cases u with
  | none =>
    have full : (interior (peak s (Q.quad i).body)).Nonempty := by
      let g := Q.quad i
      let x := orderedBase g (0,false) s
      have rank := ordered_independent g (0,false) (f.compact i).isClosed (interior_subset hs)
        (f.visible_inside i hs) base
      have sub : range (Frame.framePart x) ⊆ range x := by
        rintro _ ⟨j,rfl⟩
        fin_cases j
        · exact mem_range_self 0
        · exact mem_range_self 1
        · exact mem_range_self 2
        · exact mem_range_self 4
      rw [← ordered_body g (0,false)]
      exact ⟨_,interior_mono (convexHull_mono sub) (CenterSplit.center_mem rank)⟩
    exact (Q.quad i).peak_lateral full cv ex
  | some j =>
    change Convex ℝ (f.side i j ∩ _) at cv
    change IsExtreme ℝ (f.side i j) (f.side i j ∩ _) at ex
    change IsExtreme ℝ (peak s (f.side i j)) (peak s (f.side i j ∩ _))
    rw [← f.triangle] at cv ex ⊢
    exact PyramidFaces.cone_extreme (f.four_independent i hs j) cv ex

theorem part_disjoint (i) {s} (hs : s ∈ interior (f.body i)) {u v} (ne : u ≠ v) :
    Disjoint (interior (f.part i s u)) (f.part i s v) := by
  refine disjoint_left.mpr fun x hx hy => ne (f.tile_inj i ((f.facet i u).2 _ (f.facet i v).1 ?_))
  have sub : f.part i s u ⊆ f.part i s v :=
    (FacetGeometry.extreme_interior (f.part_meet i hs u v) hx
      ⟨interior_subset hx,hy⟩).symm.subset.trans inter_subset_right
  rw [← (f.split i hs).2.1,← (f.split i hs).2.1]
  exact inter_subset_inter sub Subset.rfl

end Fan
end PolyHex.Prescribed.Unnumbered.Pairing
