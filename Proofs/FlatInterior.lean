import FlatTransport

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}

theorem avoid_side (d : Domain K) {S : Set X} (cv : Convex ℝ S)
    (off : ∀ x ∈ S, x ∉ frontier K) (hit : (S ∩ K).Nonempty) : S ⊆ K := by
  have inside : S ∩ K ⊆ interior K := by
    intro x h
    exact by_contra fun b => off x h.1 ⟨subset_closure h.2,b⟩
  have sub : S ⊆ interior K ∪ Kᶜ := by
    intro x h
    by_cases m : x ∈ K
    · exact Or.inl (inside ⟨h,m⟩)
    exact Or.inr m
  exact (cv.isPreconnected.subset_left_of_subset_union isOpen_interior
    d.compact.isClosed.isOpen_compl (disjoint_left.mpr (fun _ a b => b (interior_subset a)))
    sub (hit.mono (subset_inter inter_subset_left inside))).trans interior_subset

theorem flat (d : Domain K) (k : p ∈ K) (o : IsOpen U) (a : p ∈ U)
    (L : X →ₗ[ℝ] ℝ) (nz : L ≠ 0) (onplane : ∀ z ∈ U ∩ frontier K, L z = L p) :
    Local K p := by
  have h : Patch K U p {L} :=
    ⟨o,finite_singleton _,fun _ m => (mem_singleton_iff.mp m).symm ▸ nz,
      fun z m => ⟨L,rfl,onplane z m⟩⟩
  obtain ⟨r,b,s⟩ := Metric.isOpen_iff.mp o p a
  let V := Metric.ball p r
  have cs : Convex ℝ V := convex_ball _ _
  refine ⟨r,b,?_⟩
  intro x hx y hy l t i j e
  let z := l • x + t • y
  have c : z ∈ V := cs hx.2 hy.2 i j e
  refine ⟨?_,c⟩
  change z ∈ K
  rcases lt_trichotomy (L z) (L p) with lt|eq|gt
  · by_contra no
    have side : K ∩ V ⊆ {u | L p ≤ L u} := by
      intro u m
      change L p ≤ L u
      exact le_of_not_gt fun g => no (avoid_side d
        (cs.inter (convex_halfSpace_lt L.isLinear (L p)))
        (fun w hw f => (ne_of_lt hw.2) (onplane w ⟨s hw.1,f⟩))
        ⟨u,⟨m.2,g⟩,m.1⟩ ⟨c,lt⟩)
    exact (not_le.mpr lt) ((convex_halfSpace_ge L.isLinear _ ) (side hx) (side hy) i j e)
  · exact (same d h (x:=p) (y:=z) (by rintro M (rfl : M = L); exact eq.symm)
      ((cs.segment_subset (Metric.mem_ball_self b) c).trans s)).mp k
  · by_contra no
    have side : K ∩ V ⊆ {u | L u ≤ L p} := by
      intro u m
      change L u ≤ L p
      exact le_of_not_gt fun g => no (avoid_side d
        (cs.inter (convex_halfSpace_gt L.isLinear (L p)))
        (fun w hw f => (ne_of_gt hw.2) (onplane w ⟨s hw.1,f⟩))
        ⟨u,⟨m.2,g⟩,m.1⟩ ⟨c,gt⟩)
    exact (not_le.mpr gt) ((convex_halfSpace_le L.isLinear _ ) (side hx) (side hy) i j e)

end PolyHex.Prescribed.Unnumbered.Unbent
