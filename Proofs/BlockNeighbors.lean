import CoarseContacts

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical TriangleNeighbors
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (p : Plan Q)

theorem block_convex (u) : Convex ℝ (p.block u) := by
  unfold block
  cases numbering u.2 with
  | none => exact p.f.cv _
  | some k => cases k <;> exact convex_convexHull ℝ _

theorem block_full (d : Domain K) (u) : (interior (p.block u)).Nonempty := by
  unfold block
  rcases numbering u.2 with _|(_|j)
  · exact p.f.full _
  · have h := p.pyramid_targets u.1 d
    rw [← h.2.2.2]
    have sub : range (Frame.framePart (p.rightBase u.1)) ⊆ range (p.rightBase u.1) := by
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact mem_range_self 0
      · exact mem_range_self 1
      · exact mem_range_self 2
      · exact mem_range_self 4
    exact ⟨_,interior_mono (convexHull_mono sub) (CenterSplit.center_mem h.2.1)⟩
  · rw [← (p.nondegenerate u.1 j).2]
    exact ⟨_,CenterSplit.center_mem (p.nondegenerate u.1 j).1⟩

theorem block_private (d : Domain K) {a b x} (hx : x ∈ interior (p.block a))
    (hit : x ∈ p.block b) : a = b := by
  by_contra ne
  exact disjoint_left.mp (p.disjoint d ne) hx hit

/-- The two-side argument of WindowIsolation for the common-apex partition. -/
theorem neighbor (d : Domain K) {t : Fin 3 → X} (ind : AffineIndependent ℝ t)
    (i j k : BatchId F) (subi : Tri t ⊆ p.block i) (subj : Tri t ⊆ p.block j)
    (subk : Tri t ⊆ p.block k) (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  obtain ⟨L,c,nz,flat,span⟩ := plane ind
  let upper (a : BatchId F) := ∃ x ∈ interior (p.block a), c < L x
  let lower (a : BatchId F) := ∃ x ∈ interior (p.block a), -c < (-L) x
  have takes (a : BatchId F) : upper a ∨ lower a := by
    obtain ⟨x,hx,ne⟩ := FacetGeometry.off_plane isOpen_interior (p.block_full d a) nz (t 0)
    have m : t 0 ∈ Tri t := subset_convexHull ℝ _ (mem_range_self 0)
    rw [map_sub,flat _ m] at ne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp ne) with h|h
    · exact Or.inr ⟨x,hx,neg_lt_neg h⟩
    · exact Or.inl ⟨x,hx,h⟩
  have eq_up {a b : BatchId F} (sa : Tri t ⊆ p.block a) (sb : Tri t ⊆ p.block b)
      (ha : upper a) (hb : upper b) : a = b := by
    obtain ⟨x,hx,hit⟩ := shared_interior sa sb (p.block_convex a) (p.block_convex b) (p.block_meet d a b)
      flat span ha hb
    exact p.block_private d hx hit
  have negFlat (x) (hx : x ∈ Tri t) : (-L) x = -c := congrArg Neg.neg (flat x hx)
  have negSpan (x) (hx : (-L) x = -c) : x ∈ affineSpan ℝ (range t) :=
    span x (neg_injective hx)
  have eq_down {a b : BatchId F} (sa : Tri t ⊆ p.block a) (sb : Tri t ⊆ p.block b)
      (ha : lower a) (hb : lower b) : a = b := by
    obtain ⟨x,hx,hit⟩ := shared_interior sa sb (p.block_convex a) (p.block_convex b) (p.block_meet d a b)
      negFlat negSpan ha hb
    exact p.block_private d hx hit
  rcases takes i with h|h
  · exact eq_down subj subk
      ((takes j).resolve_left (fun u => ij (eq_up subi subj h u)))
      ((takes k).resolve_left (fun u => ik (eq_up subi subk h u)))
  · exact eq_up subj subk
      ((takes j).resolve_right (fun u => ij (eq_down subi subj h u)))
      ((takes k).resolve_right (fun u => ik (eq_down subi subk h u)))

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
