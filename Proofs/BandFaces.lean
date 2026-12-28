import AffineBand

namespace PolyHex.Prescribed.Unnumbered.Lift.Band
open Set Cubical BoundaryQuads
noncomputable section
variable {S : Set X} (b c : Band S)
variable {p q : Y} {a t : ℝ}

theorem strip_convex (k : Convex ℝ S) : Convex ℝ b.strip := by
  intro p hp q hq a t ha ht sum
  refine ⟨k hp.1 hq.1 ha ht sum,?_,?_⟩
  · change b.lo (a • p.1 + t • q.1) ≤ a * p.2 + t * q.2
    rw [b.lower.2 _ _ _ _ sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha) (mul_le_mul_of_nonneg_left hq.2.1 ht)
  · change a * p.2 + t * q.2 ≤ b.hi (a • p.1 + t • q.1)
    rw [b.upper.2 _ _ _ _ sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 ht)

theorem tight {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) (ha : 0 < a) (ht : 0 < t) :
    a * x + t * y = a * u + t * v ↔ x = u ∧ y = v := by
  refine ⟨fun e => ?_,fun ⟨f,g⟩ => by rw [f,g]⟩
  have i := mul_le_mul_of_nonneg_left hx ha.le
  have j := mul_le_mul_of_nonneg_left hy ht.le
  exact ⟨mul_left_cancel₀ ha.ne' (by linarith only [i,j,e]),
    mul_left_cancel₀ ht.ne' (by linarith only [i,j,e])⟩

theorem low_mix (m : p ∈ b.strip) (n : q ∈ b.strip)
    (ha : 0 < a) (ht : 0 < t) (sum : a+t = 1) :
    (a • p + t • q).2 = b.lo (a • p + t • q).1 ↔
      p.2 = b.lo p.1 ∧ q.2 = b.lo q.1 := by
  change a * p.2 + t * q.2 = b.lo (a • p.1 + t • q.1) ↔ _
  rw [b.lower.2 _ _ _ _ sum,eq_comm,tight m.2.1 n.2.1 ha ht]
  exact and_congr eq_comm eq_comm

theorem high_mix (m : p ∈ b.strip) (n : q ∈ b.strip)
    (ha : 0 < a) (ht : 0 < t) (sum : a+t = 1) :
    (a • p + t • q).2 = b.hi (a • p + t • q).1 ↔
      p.2 = b.hi p.1 ∧ q.2 = b.hi q.1 := by
  change a * p.2 + t * q.2 = b.hi (a • p.1 + t • q.1) ↔ _
  rw [b.upper.2 _ _ _ _ sum,tight m.2.2 n.2.2 ha ht]

/-- The normalized height map need not commute with convex combinations.
    Membership in every face does commute. -/
theorem mix_face (k : Convex ℝ S) (D : Poset4 c.strip)
    (m : p ∈ b.strip) (n : q ∈ b.strip) (ha : 0 < a) (ht : 0 < t) (sum : a+t = 1) :
    b.send c (a • p + t • q) ∈ D.val ↔ a • b.send c p + t • b.send c q ∈ D.val := by
  have i := b.strip_convex k m n ha.le ht.le sum
  have j := b.transport c i
  have x := b.transport c m
  have y := b.transport c n
  have r := c.strip_convex k x y ha.le ht.le sum
  have low := (b.on_lower c i).trans ((b.low_mix m n ha ht sum).trans
    ((and_congr (b.on_lower c m) (b.on_lower c n)).symm.trans (c.low_mix x y ha ht sum).symm))
  have high := (b.on_upper c i).trans ((b.high_mix m n ha ht sum).trans
    ((and_congr (b.on_upper c m) (b.on_upper c n)).symm.trans (c.high_mix x y ha ht sum).symm))
  exact ⟨c.saturated D j r rfl low.mp high.mp,c.saturated D r j rfl low.mpr high.mpr⟩

def pull (k : Convex ℝ S) (D : Poset4 c.strip) : Poset4 b.strip :=
  ⟨b.strip ∩ (b.send c) ⁻¹' D.val,by
    refine ⟨convex_iff_openSegment_subset.mpr ?_,inter_subset_left,?_⟩
    · rintro p ⟨m,h⟩ q ⟨n,g⟩ _ ⟨a,t,ha,ht,sum,rfl⟩
      exact ⟨b.strip_convex k m n ha.le ht.le sum,
        (b.mix_face c k D m n ha ht sum).mpr (D.property.1 h g ha.le ht.le sum)⟩
    · rintro p m q n _ ⟨_,h⟩ ⟨a,t,ha,ht,sum,rfl⟩
      have both := D.property.2.2 (b.transport c m) (b.transport c n)
        ((b.mix_face c k D m n ha ht sum).mp h) ⟨a,t,ha,ht,sum,rfl⟩
      exact ⟨⟨m,both.1⟩,⟨n,both.2⟩⟩⟩

theorem undo (k : Convex ℝ S) (D : Poset4 b.strip) : b.pull c k (c.pull b k D) = D := by
  apply Subtype.ext
  ext p
  change (p ∈ b.strip ∧ b.send c p ∈ c.strip ∧ c.send b (b.send c p) ∈ D.val) ↔ _
  constructor
  · rintro ⟨m,_,h⟩
    rwa [b.inverse c m] at h
  · intro h
    have m := D.property.2.1 h
    exact ⟨m,b.transport c m,by rwa [b.inverse c m]⟩

def faces (k : Convex ℝ S) : Poset4 b.strip ≃o Poset4 c.strip where
  toFun := c.pull b k
  invFun := b.pull c k
  left_inv := b.undo c k
  right_inv := c.undo b k
  map_rel_iff' := by
    intro A D
    change (c.pull b k A).val ⊆ (c.pull b k D).val ↔ A.val ⊆ D.val
    refine ⟨fun sub x h => ?_,fun sub _ e => ⟨e.1,sub e.2⟩⟩
    have m := A.property.2.1 h
    have e : c.send b (b.send c x) ∈ D.val :=
      (sub (show b.send c x ∈ (c.pull b k A).val from
        ⟨b.transport c m,show c.send b (b.send c x) ∈ A.val by rwa [b.inverse c m]⟩)).2
    rwa [b.inverse c m] at e

end
end PolyHex.Prescribed.Unnumbered.Lift.Band
