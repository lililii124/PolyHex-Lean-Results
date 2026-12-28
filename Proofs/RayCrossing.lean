import RayCount

namespace PolyHex.Prescribed.Unnumbered.Ray
open Set Cubical

noncomputable def atTime (x v : X) (t : ℝ) := x + t • v

theorem continuous (x v) : Continuous (atTime x v) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem leaves {K : Set X} (d : Domain K) (x v : X) (hv : v 0 = 1)
    (t : ℝ) : ∃ b, t < b ∧ atTime x v b ∉ K := by
  obtain ⟨y,_,top⟩ := d.compact.exists_isMaxOn d.connected.nonempty (continuous_apply 0).continuousOn
  refine ⟨max t (y 0 - x 0) + 1,by linarith [le_max_left t (y 0-x 0)],?_⟩
  intro h
  have e : atTime x v (max t (y 0-x 0) + 1) 0 ≤ y 0 := top h
  simp only [atTime,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,mul_one] at e
  linarith [le_max_right t (y 0-x 0)]

theorem straddle {U : Set ℝ} {t : ℝ} (op : IsOpen U) (ht : t ∈ U) :
    ∃ a ∈ U, ∃ b ∈ U, a < t ∧ t < b := by
  obtain ⟨r,p,h⟩ := Metric.isOpen_iff.mp op t ht
  have q := half_pos p
  refine ⟨t-r/2,h ?_,t+r/2,h ?_,by linarith,by linarith⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith

theorem switch {x v : X} {t a b : ℝ} (L : X →ₗ[ℝ] ℝ) (r : ℝ)
    (e : L (atTime x v t) = r) (nz : L v ≠ 0) (l : a < t) (h : t < b) :
    L (atTime x v a) ≠ r ∧ L (atTime x v b) ≠ r ∧
      ¬(L (atTime x v a) < r ↔ L (atTime x v b) < r) := by
  simp only [atTime,map_add,map_smul,smul_eq_mul] at e ⊢
  rcases lt_or_gt_of_ne nz with n|n
  · have left : r < L x + a * L v := by linarith [mul_lt_mul_of_neg_right l n]
    have right : L x + b * L v < r := by linarith [mul_lt_mul_of_neg_right h n]
    exact ⟨left.ne',right.ne,fun f => lt_asymm left (f.mpr right)⟩
  · have left : L x + a * L v < r := by linarith [mul_lt_mul_of_pos_right l n]
    have right : r < L x + b * L v := by linarith [mul_lt_mul_of_pos_right h n]
    exact ⟨left.ne,right.ne',fun f => lt_asymm right (f.mp left)⟩

variable {I : Type} [Fintype I] {K : Set X} (L : I → X →ₗ[ℝ] ℝ) (r : I → ℝ)

def Generic (x v : X) :=
  (∀ i, L i v ≠ 0) ∧ ∀ t : ℝ, 0 < t → ∀ i, L i (atTime x v t) = r i →
    ∀ j, L j (atTime x v t) = r j → ∀ y, L j y = r j → L i y = r i

theorem crosses (d : Domain K) (skin : ∀ y ∈ frontier K, ∃ i, L i y = r i)
    {x v : X} (g : Generic L r x v) : Crosses K (atTime x v) := by
  intro t pos hit U op ht
  obtain ⟨i,e⟩ := skin _ hit
  obtain ⟨W,w,cv,m,p⟩ := Decode.on_one L r i (g.2 t pos i e)
  obtain ⟨a,⟨ha,aw⟩,b,⟨hb,bw⟩,l,h⟩ :=
    straddle (op.inter (w.preimage (continuous x v))) ⟨ht,m⟩
  obtain ⟨u,z,no⟩ := switch (L i) _ e (g.1 i) l h
  have nz : L i ≠ 0 := by
    intro q
    exact g.1 i (by rw [q,LinearMap.zero_apply])
  exact ⟨a,ha,b,hb,l,h,fun same => no ((Decode.sides w cv m d hit nz (r i)
    (fun y hy f => p y hy (skin y f)) aw bw u z).mp same)⟩

end PolyHex.Prescribed.Unnumbered.Ray
