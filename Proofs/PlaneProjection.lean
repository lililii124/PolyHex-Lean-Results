import FacetSystem

namespace PolyHex.Prescribed.Unnumbered.Lift.View.Plane
open Set Cubical
variable (a b : Plane) (v : Y)

/-- Normalized to zero at the viewpoint and one on the target plane. -/
noncomputable def weight (x : Y) := a.f (x-v) / a.gap v

noncomputable def project (x : Y) := v + (a.weight v x)⁻¹ • (x-v)

theorem weight_eq (h : a.gap v ≠ 0) (x : Y) :
    a.weight v x = 1 - a.gap x / a.gap v := by
  rw [weight,map_sub,← div_self h,← sub_div]
  unfold gap
  ring

theorem weight_one (h : a.gap v ≠ 0) (x) : a.weight v x = 1 ↔ a.gap x = 0 := by
  rw [a.weight_eq v h]
  constructor
  · intro e
    exact (div_eq_zero_iff.mp (show a.gap x / a.gap v = 0 by linarith)).resolve_right h
  · intro e; rw [e,zero_div,sub_zero]

theorem upper (h : 0 < a.gap v) (x) : a.weight v x ≤ 1 ↔ 0 ≤ a.gap x := by
  rw [weight,div_le_iff₀ h,map_sub,one_mul]
  unfold gap
  constructor <;> intro <;> linarith

theorem lower (h : a.gap v < 0) (x) : 1 ≤ a.weight v x ↔ 0 ≤ a.gap x := by
  rw [weight,le_div_iff_of_neg h,map_sub,one_mul]
  unfold gap
  constructor <;> intro <;> linarith

theorem blend (x y : Y) (r s : ℝ) (e : r+s=1) :
    r • x + s • y - v = r • (x-v) + s • (y-v) := by
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul]

theorem weight_mix (x y : Y) (r s : ℝ) (e : r+s=1) :
    a.weight v (r • x + s • y) = r*a.weight v x+s*a.weight v y := by
  rw [weight,blend v x y r s e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold weight
  ring

theorem weight_cont : Continuous (a.weight v) :=
  (a.f.continuous.comp (continuous_id.sub continuous_const)).div_const _

theorem projected (x) : b.weight v (a.project v x) =
    (a.weight v x)⁻¹ * b.weight v x := by
  change b.f (a.project v x-v) / b.gap v = (a.weight v x)⁻¹ * (b.f (x-v) / b.gap v)
  rw [project,add_sub_cancel_left,map_smul,smul_eq_mul,mul_div_assoc]

theorem inverse {x} (source : b.weight v x = 1) (target : 0 < a.weight v x) :
    b.project v (a.project v x) = x := by
  rw [project,projected,source,mul_one,inv_inv,project,add_sub_cancel_left,
    smul_smul,mul_inv_cancel₀ target.ne',one_smul,add_sub_cancel]

theorem preserves {x y z} (p : 0 < a.weight v x) (q : 0 < a.weight v y)
    (h : z ∈ openSegment ℝ x y) :
    a.project v z ∈ openSegment ℝ (a.project v x) (a.project v y) := by
  obtain ⟨r,s,m,n,e,rfl⟩ := h
  let t := a.weight v (r • x + s • y)
  have eq : t = r*a.weight v x+s*a.weight v y := a.weight_mix v x y r s e
  have pos : 0 < t := eq.symm ▸ add_pos (mul_pos m p) (mul_pos n q)
  let u := t⁻¹*(r*a.weight v x)
  let w := t⁻¹*(s*a.weight v y)
  have sum : u+w=1 := by
    unfold u w
    rw [← mul_add,← eq,inv_mul_cancel₀ pos.ne']
  have l : u * (a.weight v x)⁻¹ = t⁻¹*r := by
    unfold u
    rw [mul_assoc,mul_assoc,mul_inv_cancel₀ p.ne',mul_one]
  have k : w * (a.weight v y)⁻¹ = t⁻¹*s := by
    unfold w
    rw [mul_assoc,mul_assoc,mul_inv_cancel₀ q.ne',mul_one]
  refine ⟨u,w,mul_pos (inv_pos.mpr pos) (mul_pos m p),mul_pos (inv_pos.mpr pos) (mul_pos n q),
    sum,?_⟩
  change u • (v + (a.weight v x)⁻¹ • (x-v)) + w • (v + (a.weight v y)⁻¹ • (y-v)) =
    v + t⁻¹ • (r • x + s • y - v)
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,sum,one_smul,smul_smul,smul_smul,l,k,
    blend v x y r s e,smul_add,smul_smul,smul_smul]

end PolyHex.Prescribed.Unnumbered.Lift.View.Plane
