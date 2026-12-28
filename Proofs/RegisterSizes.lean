import RayWidths
import Mathlib.Data.Rat.Lemmas

namespace PolyHex.Prescribed.Unnumbered.RatGeom

theorem Scalar.sizes {x : ℚ} {b} (h : Scalar b x) :
    x.num.natAbs.size ≤ b ∧ x.den.size ≤ b := by
  obtain ⟨k,e,p,d,n,u,v,a⟩ := h
  obtain ⟨s,ps,ds⟩ := Rat.num_den_mk n (show x = Rat.divInt p d by
    rw [Rat.divInt_eq_div,a])
  have ne : s ≠ 0 := fun z => n (ds.trans (by rw [z,zero_mul]))
  have lo : 1 ≤ s.natAbs := Int.natAbs_pos.mpr ne
  have grow : 2^k < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide) e
  rw [ps,Int.natAbs_mul] at u
  rw [ds,Int.natAbs_mul,Int.natAbs_cast] at v
  constructor
  · apply Nat.size_le.mpr
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ lo).trans u) grow
  · apply Nat.size_le.mpr
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ lo).trans v) grow

/-- Query registers include the candidate positions and all centroids
on which the ray procedure may be invoked. -/
inductive Query (w : HexInput) : Point → Prop
  | candidate (x) (h : x ∈ candidates w) : Query w x
  | sample (x) (h : x ∈ inventory w) : Query w x
  | mean (i j k) : Query w ((3:ℚ)⁻¹ • (point w i + point w j + point w k))

variable {w : HexInput}
local notation "b₀" => budget (bitLength w)

theorem Query.bound {x : Point} (q : Query w x) : Vec (17000*b₀) x := by
  cases q with
  | candidate x h => exact (candidate_width w x h).widen (by omega)
  | sample x h => exact (sample_width w x h).widen (by omega)
  | mean i j k => exact query_width w i j k

/-- Registers of the geometric decision. A comparison is evaluated by
taking the sign of an exact difference. -/
inductive Register (w : HexInput) : ℚ → Prop
  | input (i j) : Register w (w.point i j)
  | plane (i j) : Register w ((wall w i).n j)
  | shift (i) : Register w (wall w i).d
  | query {x} (q : Query w x) (j) : Register w (x j)
  | value {x} (q : Query w x) (i) : Register w ((wall w i).value x)
  | offset {x} (q : Query w x) (i) : Register w (gap (wall w i) x)
  | auxiliary {x} (q : Query w x) (i j) : Register w (avoid (wall w) x i j)
  | direction (n) (h : n ≤ trials w.nf) (j) : Register w (ray n j)
  | test {x} (q : Query w x) (n) (h : n ≤ trials w.nf) (i) :
      Register w (dot (avoid (wall w) x i) (ray n))
  | timeAt {x} (q : Query w x) (i) : Register w (time (wall w i) x (aim (wall w) x))
  | hit {x} (q : Query w x) (i j) : Register w
      ((x + time (wall w i) x (aim (wall w) x) • aim (wall w) x) j)
  | side {x} (q : Query w x) (i k) : Register w
      ((wall w k).value (x + time (wall w i) x (aim (wall w) x) • aim (wall w) x))

theorem Register.bound {r} (h : Register w r) : Scalar (311406*b₀) r := by
  cases h with
  | input i j => exact (original_width w i j).widen (by omega)
  | plane i j => exact ((wall_width w i).1 j).widen (by omega)
  | shift i => exact (wall_width w i).2.widen (by omega)
  | query q j => exact (q.bound j).widen (by omega)
  | value q i => exact (evaluation_width w (q.bound.widen (by omega)) i).widen (by omega)
  | offset q i => exact (gap_width w q.bound i).widen (by omega)
  | auxiliary q i j => exact (normal_width w q.bound i j).widen (by omega)
  | direction n h j => exact (ray_width w h j).widen (by omega)
  | test q n h i => exact test_width w q.bound h i
  | timeAt q i => exact (time_width w q.bound (aim_width w _) i).widen (by omega)
  | hit q i j => exact (hit_width w q.bound (aim_width w _) i j).widen (by omega)
  | side q i k =>
    exact (evaluation_width w (hit_width w q.bound (aim_width w _) i) k).widen (by omega)

theorem Register.sizes {r} (h : Register w r) :
    r.num.natAbs.size ≤ width (bitLength w) ∧ r.den.size ≤ width (bitLength w) :=
  (h.bound.widen (show 311406*b₀ ≤ width (bitLength w) by unfold width; omega)).sizes

theorem Register.comparison {r s} (a : Register w r) (b : Register w s) :
    (r-s).num.natAbs.size ≤ width (bitLength w) ∧ (r-s).den.size ≤ width (bitLength w) :=
  (compare_width w a.bound b.bound).sizes

end PolyHex.Prescribed.Unnumbered.RatGeom
