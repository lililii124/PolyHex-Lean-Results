import ZonoSupports
import SegmentSum

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (Z : SumData n) {B : Finset Tuple} {P M : Form}

theorem forced {t} (m : bounds t) (h : Z.point t ∈ peak M (peak P Z.solid))
    {i} (u : P (Z.edge i) = 0) (v : M (Z.edge i) ≠ 0) :
    0 < t i ↔ 0 < M (Z.edge i) := by
  have k (a) (ma : a ∈ Icc (0:ℝ) 1) : (a-t i) * M (Z.edge i) ≤ 0 := by
    have b := Z.adjust m i ma
    have c : Z.point t + (a-t i) • Z.edge i ∈ peak P Z.solid := by
      refine ⟨b,fun y hy => ?_⟩
      rw [map_add,map_smul,u,smul_zero,add_zero]
      exact h.1.2 y hy
    have w := h.2 _ c
    rwa [map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at w
  constructor
  · intro l
    rcases lt_or_gt_of_ne v with b|b
    · exact False.elim ((not_lt.mpr (k 0 (by simp))) (mul_pos_of_neg_of_neg
        (sub_neg.mpr l) b))
    exact b
  · intro l
    exact zero_lt_one.trans_le (sub_nonpos.mp
      (nonpos_of_mul_nonpos_left (k 1 (by simp)) l))

theorem codes (a : Admissible Z.solid B) (nz : P ≠ 0) :
    ∃ c : Fin 4 → Fin n → Bool, ∀ L : Form, ∃ r, ∀ j,
      P (Z.edge j) = 0 → L (Z.edge j) ≠ 0 →
        (c r j = true ↔ 0 < L (Z.edge j)) := by
  obtain ⟨v,m,p⟩ := four_points a nz
  choose t b e using (show ∀ i, ∃ t, bounds t ∧ Z.point t = v i from m)
  refine ⟨fun i j => decide (0 < t i j),fun L => ?_⟩
  obtain ⟨r,k⟩ := p L
  refine ⟨r,fun j u w => ?_⟩
  rw [← e] at k
  exact (decide_eq_true_iff).trans (Z.forced (b r) k u w)

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
