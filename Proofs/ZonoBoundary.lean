import ZonoParameters

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

theorem name_three {T : Finset (Fin n)} (h : T.card = 3) :
    ∃ f : Triple n, ∀ j, j ∈ range f ↔ j ∈ T := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥T = 3 from
    (Fintype.card_coe _).trans h)).symm
  refine ⟨⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩,?_⟩
  intro j
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro m
  exact ⟨e.symm ⟨j,m⟩,congrArg Subtype.val (e.apply_symm_apply ⟨j,m⟩)⟩

namespace Data
variable (D : Data n) {x : X} {P : Form}

theorem kill_triple (P : Form) (f : Triple n) (e : ∀ i, P (D.edge (f i)) = 0) :
    P = 0 := by
  have eq (Q : Form) (q : ∀ i, Q (D.edge (f i)) = 0) : Q = D.plane 0 f :=
    D.unique_plane _ _ Q q
  exact (eq P e).trans (eq 0 (fun _ => rfl)).symm

theorem zeros_in_triple (u : P ≠ 0) :
    ∃ f : Triple n, ∀ j, P (D.edge j) = 0 → j ∈ range f := by
  classical
  let S := Finset.univ.filter (fun j => P (D.edge j) = 0)
  have z (j) : j ∈ S ↔ P (D.edge j) = 0 := by simp [S]
  have h : S.card ≤ 3 := by
    by_contra! bad
    obtain ⟨T,sub,e⟩ := Finset.exists_subset_card_eq bad.le
    obtain ⟨f,r⟩ := name_three e
    exact u (D.kill_triple P f (fun i => (z _).mp (sub ((r _).mp (mem_range_self i)))))
  have three : 3 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,← Fintype.card_fin 3]
    exact Fintype.card_le_of_injective _ D.first.injective
  obtain ⟨T,sub,_,e⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) h three
  obtain ⟨f,r⟩ := name_three e
  exact ⟨f,fun j k => (r _).mpr (sub ((z _).mpr k))⟩

theorem support_at (cv : Convex ℝ D.solid) (m : D.solid.Nonempty)
    (reg : closure (interior D.solid) = D.solid) (fr : x ∈ frontier D.solid) :
    ∃ P : Form, P ≠ 0 ∧ ∀ y ∈ D.solid, P y ≤ P x := by
  obtain ⟨F,h⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior fr.2
  have ne : (interior D.solid).Nonempty := Nonempty.of_closure (reg.symm ▸ m)
  obtain ⟨y,k⟩ := ne
  refine ⟨F.toLinearMap,?_,?_⟩
  · intro e
    have q : F.toLinearMap y < F.toLinearMap x := h y k
    rw [e] at q
    exact (lt_irrefl (0:ℝ)) q
  · have weak : D.solid ⊆ {z | F z ≤ F x} :=
      reg.symm.subset.trans (closure_minimal (fun z p => (h _ p).le)
        (isClosed_le F.continuous continuous_const))
    exact fun _ a => weak a

theorem fixed (t : Params n) (ht : bounds t) (h : ∀ y ∈ D.solid, P y ≤ P (D.point t))
    (j : Fin n) (nz : P (D.edge j) ≠ 0) :
    t j = if 0 < P (D.edge j) then 1 else 0 := by
  let v : ℝ := if 0 < P (D.edge j) then 1 else 0
  let u := t + Pi.single j (v-t j)
  have a : bounds u := by
    intro k
    by_cases e : k = j
    · subst k
      change t j + (Pi.single j (v-t j) : Params n) j ∈ Icc (0:ℝ) 1
      rw [Pi.single_eq_same,add_comm,sub_add_cancel]
      unfold v
      split <;> simp
    simpa only [u,Pi.add_apply,Pi.single_eq_of_ne e,add_zero] using ht k
  have diff : D.point u = D.point t + (v-t j) • D.edge j := by
    simp only [point,u,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_assoc]
    rw [Finset.sum_eq_single j (f := fun k => (Pi.single j (v-t j) : Params n) k • D.edge k)]
    · simp
    · intro i _ r
      simp [Pi.single_eq_of_ne r]
    · simp
  have k := h (D.point u) ⟨u,a,rfl⟩
  rw [diff,map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at k
  change t j = v
  have e : t j ∈ Icc (0:ℝ) 1 := ht j
  rcases lt_or_gt_of_ne nz with n|n
  · have l := nonneg_of_mul_nonpos_left k n
    simp only [v,if_neg (lt_asymm n)] at l ⊢
    exact le_antisymm (sub_nonneg.mp l) e.1
  have l := nonpos_of_mul_nonpos_left k n
  simp only [v,if_pos n] at l ⊢
  exact le_antisymm e.2 (sub_nonpos.mp l)

end Data
end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
