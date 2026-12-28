import BoundaryAlgorithm

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

theorem improve (L : X →ₗ[ℝ] ℝ) (nz : L ≠ 0) {x} (h : x ∈ interior K) :
    ∃ y ∈ K, L x < L y := by
  obtain ⟨u,hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! no
    exact nz (LinearMap.ext no)
  obtain ⟨v,pos⟩ : ∃ v, 0 < L v := by
    rcases hu.lt_or_lt with t|t
    · exact ⟨-u,by rw [map_neg]; linarith⟩
    · exact ⟨u,t⟩
  have cont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have m : (0:ℝ) ∈ (fun t : ℝ => x+t • v) ⁻¹' interior K := by simpa using h
  obtain ⟨r,hr,inc⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage cont) _ m
  have half := half_pos hr
  have mem : r/2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos half]
    linarith
  refine ⟨_,interior_subset (inc mem),?_⟩
  change L x < L (x+(r/2) • v)
  rw [map_add,map_smul,smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos half pos)

theorem strict_support (d : Domain K) (L : X →ₗ[ℝ] ℝ) (nz : L ≠ 0) (b : ℝ)
    (h : ∀ x ∈ frontier K, L x ≤ b) : ∀ x ∈ interior K, L x < b := by
  obtain ⟨y,m,p⟩ := d.compact.exists_isMaxOn d.connected.nonempty
    (PlaneCut.linear_continuous L).continuousOn
  have top : y ∈ frontier K := by
    refine ⟨subset_closure m,fun e => ?_⟩
    obtain ⟨z,k,t⟩ := improve L nz e
    exact t.not_le (p k)
  intro x a
  obtain ⟨z,k,t⟩ := improve L nz a
  exact t.trans_le ((p k).trans (h y top))

def supports (w : HexInput) : Bool :=
  decide (∀ i : Fin w.nf × Bool, let a := wall w (i,0)
    (∀ j, a.value (w.point j) ≤ a.d) ∨ (∀ j, a.d ≤ a.value (w.point j)))

variable (N : Names Q w)
include N in
theorem Names.upper (L : X →ₗ[ℝ] ℝ) (b : ℝ)
    (h : ∀ i, L (cast (w.point i)) ≤ b) : ∀ x ∈ frontier K, L x ≤ b := by
  intro x hx
  obtain ⟨i,k⟩ := (Q.skin x).mp hx
  have sub : range (Q.quad i).v ⊆ {p | L p ≤ b} := by
    rintro _ ⟨j,rfl⟩
    rw [← N.read]
    exact h _
  exact convexHull_min sub (convex_halfSpace_le L.isLinear b) k

include N in
theorem Names.convex (d : Domain K) (h : supports w = true) : Convex ℝ K := by
  have sides := of_decide_eq_true h
  have cv : Convex ℝ (interior K) := by
    rw [convex_iff_segment_subset]
    intro x hx y hy
    have avoid : ∀ z ∈ segment ℝ x y, z ∉ frontier K := by
      intro z hz t
      obtain ⟨j,g⟩ := (Q.triangle_skin (fun _ => false) z).mp t
      let a := wall w ((N.face j.1,j.2),0)
      have eq : a.linear z = a.offset := ((N.planes.triangle j z).mp g).2
      have nz : a.linear ≠ 0 := N.all_nonzero _
      rcases sides (N.face j.1,j.2) with p|p
      · have ext : ∀ i, a.linear (cast (w.point i)) ≤ a.offset := by
          intro i
          rw [Wall.value_cast,Wall.offset,Rat.cast_le]
          exact p i
        have e := strict_support d a.linear nz _ (N.upper _ _ ext)
        have w' : a.linear z < a.offset :=
          (convex_halfSpace_lt a.linear.isLinear a.offset).segment_subset (e x hx) (e y hy) hz
        exact w'.ne eq
      · have ext : ∀ i, (-a.linear) (cast (w.point i)) ≤ -a.offset := by
          intro i
          rw [LinearMap.neg_apply,neg_le_neg_iff,Wall.value_cast,Wall.offset,Rat.cast_le]
          exact p i
        have e := strict_support d (-a.linear) (neg_ne_zero.mpr nz) _ (N.upper _ _ ext)
        have w' : (-a.linear) z < -a.offset :=
          (convex_halfSpace_lt (-a.linear).isLinear _).segment_subset (e x hx) (e y hy) hz
        exact w'.ne (congrArg Neg.neg eq)
    intro z hz
    have m := (Decode.constant d.compact.isClosed (convex_segment x y).isPreconnected avoid
      (left_mem_segment ℝ x y) hz).mp (interior_subset hx)
    exact by_contra fun bad => avoid z hz ⟨subset_closure m,bad⟩
  rw [← d.solid]
  exact cv.closure

end PolyHex.Prescribed.Unnumbered.RatGeom
