import FiniteExceptions

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}
open Cone (ray ray_continuous)

/-- A viewpoint can be moved within an open set. A point strictly before
the far endpoint then lies in the interior of the union of the segments. -/
theorem open_cone {W : Set X} (o : IsOpen W) {w z : X} (m : w ∈ W)
    (h : ∀ x ∈ W, segment ℝ z x ⊆ K) {r s : ℝ} (a : 0 ≤ r) (b : 0 < s)
    (e : r+s=1) : r • z + s • w ∈ interior K := by
  let f := fun y : X => s⁻¹ • (y-r • z)
  have cont : Continuous f := (continuous_id.sub continuous_const).const_smul _
  have sub : f ⁻¹' W ⊆ K := by
    intro y hy
    refine h (f y) hy ⟨r,s,a,b.le,e,?_⟩
    unfold f
    rw [smul_inv_smul₀ b.ne',add_sub_cancel]
  apply interior_maximal sub (o.preimage cont)
  rw [mem_preimage]
  unfold f
  rwa [add_sub_cancel_left,inv_smul_smul₀ b.ne']

theorem forbidden {W : Set X} (o : IsOpen W) {w : X} (m : w ∈ W)
    (bd : p ∈ frontier K) {t : ℝ} (b : 0 < t)
    (h : ∀ x ∈ W, segment ℝ (ray p (p-w) t) x ⊆ K) : False := by
  have n := add_pos (show (0:ℝ)<1 from one_pos) b
  have eq : (1+t)⁻¹ + (1+t)⁻¹*t = 1 := by
    calc
      _ = (1+t)⁻¹ * (1+t) := by ring
      _ = 1 := inv_mul_cancel₀ n.ne'
  have hit := open_cone o m h (inv_pos.mpr n).le (mul_pos (inv_pos.mpr n) b) eq
  have core : ray p (p-w) t + t • w = (1+t) • p := by
    rw [ray,smul_sub,add_assoc,sub_add_cancel,add_smul,one_smul]
  rw [← smul_smul,← smul_add,core,inv_smul_smul₀ n.ne'] at hit
  exact bd.2 hit

theorem forward_step {w y : X} {a b : ℝ} (hb : 0 < b)
    (eq : a+b = 1) (e : a • w + b • y = p)
    {t : ℝ} (ht : 0 < t) (small : t < a / b) : ray p (p-w) t ∈ segment ℝ w y := by
  have sub := (lt_div_iff₀ hb).mp small
  refine ⟨a-t*b,b+t*b,(sub_pos.mpr sub).le,(add_pos hb (mul_pos ht hb)).le,
    by linarith,?_⟩
  rw [← e]
  ext j
  simp only [ray,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show a = 1-b by linarith]
  ring

theorem move_forward {w u : X} {A : Set (X →ₗ[ℝ] ℝ)}
    (h : Patch K U p A) (strip : segment ℝ p u ⊆ U)
    (eq : ∀ L ∈ A, L p = L u)
    {V : Set X} (op : IsOpen V) (m : u ∈ V) {r : ℝ} (b : 0 < r) :
    ∃ t ∈ Ioo (0:ℝ) r, ray u (u-w) t ∈ V ∧
      segment ℝ (ray p (p-w) t) (ray u (u-w) t) ⊆ U ∧
      ∀ L ∈ A, L (ray p (p-w) t) = L (ray u (u-w) t) := by
  have c := ray_continuous p (p-w)
  have g := ray_continuous u (u-w)
  have v := (op.preimage g).inter (family c g h.1)
  have z : 0 ∈ ray u (u-w) ⁻¹' V ∩
      {t | segment ℝ (ray p (p-w) t) (ray u (u-w) t) ⊆ U} := by
    simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,ray,zero_smul,add_zero]
    exact ⟨m,strip⟩
  obtain ⟨l,k,⟨x,y⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.mem_nhds z)
  obtain ⟨t,a,le⟩ := exists_between (lt_min y b)
  have hit := sub (show t ∈ Ioo l k from ⟨x.trans a,le.trans_le (min_le_left _ _)⟩)
  refine ⟨t,⟨a,le.trans_le (min_le_right _ _)⟩,hit.1,hit.2,fun L e => ?_⟩
  simp only [ray,map_add,map_smul,map_sub,eq L e]

end PolyHex.Prescribed.Unnumbered.Unbent
