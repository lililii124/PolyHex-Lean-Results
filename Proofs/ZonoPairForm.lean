import ZonoPairs

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
open scoped Classical
variable {n : ℕ} (D : Data n) {B : Finset Tuple} {P Q : Form}

theorem pair_form {T : Finset (Fin n)} (e : T.card = 2) :
    ∃ P : Form, P ≠ 0 ∧ D.zeros P = T ∧
      ∀ Q : Form, T ⊆ D.zeros Q → ∃ a : ℝ, Q = a • P := by
  have l : 3 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,← Fintype.card_fin 3]
    exact Fintype.card_le_of_injective _ D.first.injective
  obtain ⟨k,m⟩ : ∃ k, k ∉ T := by
    by_contra! h
    have b := Finset.card_le_card (show Finset.univ ⊆ T from fun i _ => h i)
    omega
  have t : (insert k T).card = 3 := by simp [m,e]
  obtain ⟨f,s⟩ := name_three t
  let w : Params n := Pi.single k 1
  let L := D.plane w f
  have val (i) (h : i ∈ insert k T) : L (D.edge i) = w i := by
    obtain ⟨j,rfl⟩ := (s _).mpr h
    exact D.exact_on w f j
  have u : L (D.edge k) = 1 := (val _ (Finset.mem_insert_self _ _)).trans (Pi.single_eq_same _ _)
  have nz : L ≠ 0 := by
    intro r
    rw [r] at u
    exact zero_ne_one u
  have v : T ⊆ D.zeros L := by
    intro i b
    have ine : i ≠ k := fun z => m (z ▸ b)
    exact D.zero_iff.mpr ((val _ (Finset.mem_insert_of_mem b)).trans
      (Pi.single_eq_of_ne ine _))
  refine ⟨L,nz,(Finset.eq_of_subset_of_card_le v ((D.two_zeros nz).trans_eq e.symm)).symm,?_⟩
  intro M h
  refine ⟨M (D.edge k),sub_eq_zero.mp (D.kill_triple _ f ?_)⟩
  intro i
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rcases Finset.mem_insert.mp ((s _).mp (mem_range_self i)) with a|a
  · rw [a,u,mul_one,sub_self]
  rw [D.zero_iff.mp (h a),D.zero_iff.mp (v a),mul_zero,sub_self]

theorem opposite (d : Domain D.solid) (p : P ≠ 0) (q : Q ≠ 0)
    (e : ∃ t : ℝ, Q = t • P) (u : peak P D.solid ⊆ peak Q D.solid)
    (v : peak (-P) D.solid ⊆ peak Q D.solid) : False := by
  obtain ⟨t,rfl⟩ := e
  obtain ⟨x,h⟩ := reaches P d.compact d.connected.nonempty
  obtain ⟨y,k⟩ := reaches (-P) d.compact d.connected.nonempty
  have w : t * P x = t * P y :=
    le_antisymm ((v k).2 x h.1) ((u h).2 y k.1)
  have t0 : t ≠ 0 := fun s => q (by rw [s,zero_smul])
  have same : P x = P y := mul_left_cancel₀ t0 w
  apply not_flat d p
  refine Subset.antisymm (fun _ a => a.1) (fun z b => ⟨b,fun r m => ?_⟩)
  have l : -P z ≤ -P y := k.2 z b
  exact (h.2 r m).trans (same.le.trans (neg_le_neg_iff.mp l))

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
