import SweepBudget

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

open scoped Classical

noncomputable def sidePoints (t : Refined Q diag T) (j : Fin F × Bool) :=
  t.finite_extra.toFinset.filter (fun v => v ∈ Q.triangle diag j)

noncomputable def sideArcs (t : Refined Q diag T) (j : Fin F × Bool) :=
  (planar_budget t j).1.toFinset.filter (fun p => p.1 ∈ t.Extra)

theorem side_points {p} : p ∈ sidePoints t j ↔ p ∈ t.Extra ∧ p ∈ Q.triangle diag j := by
  simp [sidePoints]

theorem side_arcs {p} : p ∈ sideArcs t j ↔ p ∈ arcs t j ∧ p.1 ∈ t.Extra := by
  simp [sideArcs]

theorem population (t : Refined Q diag T) (j : Fin F × Bool) :
    (nodes t j).ncard ≤ 3 + (sidePoints t j).card := by
  let W := range (halfTriple (Q.quad j.1) (diag j.1) j.2)
  have s : nodes t j ⊆ W ∪ (sidePoints t j : Set X) := by
    rintro x ⟨a,i,k,e⟩
    by_cases hit : ∃ f b, (Q.quad f).v b = x
    · obtain ⟨f,b,rfl⟩ := hit
      exact Or.inl (Q.corner_in_triangle diag f b j a)
    push_neg at hit
    exact Or.inr (side_points.mpr ⟨⟨i,k,e,(Q.triangle_skin diag x).mpr ⟨j,a⟩,hit⟩,a⟩)
  have w : W.ncard ≤ 3 := by
    simpa only [Fintype.card_fin] using range_cost (halfTriple (Q.quad j.1) (diag j.1) j.2)
  exact (ncard_le_ncard s ((finite_range _).union (sidePoints t j).finite_toSet)).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add w (ncard_coe_Finset _).le))

theorem side_budget (t : Refined Q diag T) (j : Fin F × Bool) :
    (sideArcs t j).card ≤ 128 * (sidePoints t j).card := by
  by_cases h : (sideArcs t j).Nonempty
  · obtain ⟨p,m⟩ := h
    obtain ⟨a,b⟩ := side_arcs.mp m
    have pos := Finset.card_pos.mpr (show (sidePoints t j).Nonempty from
      ⟨p.1,side_points.mpr ⟨b,a.1.1⟩⟩)
    obtain ⟨fin,l⟩ := planar_budget t j
    rw [ncard_eq_toFinset_card _ fin] at l
    have le : (sideArcs t j).card ≤ fin.toFinset.card := Finset.card_filter_le _ _
    have n := population t j
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
  exact Nat.zero_le _

theorem few_through (hv : v ∈ t.Extra) :
    (Finset.univ.filter (fun j : Fin F × Bool => v ∈ Q.triangle diag j)).card ≤ 4 := by
  have f : ∃ a b, ∀ i, v ∈ (Q.quad i).body → i=a ∨ i=b := by
    rcases t.incident_quads hv with ⟨a,u⟩|⟨a,b,_,_,_,_,_,u⟩
    · exact ⟨a,a,fun i m => Or.inl ((u i).mp m)⟩
    exact ⟨a,b,fun i => (u i).mp⟩
  obtain ⟨a,b,h⟩ := f
  let g := fun k : Bool × Bool => ((if k.1 then a else b), k.2)
  have sub : Finset.univ.filter (fun j : Fin F × Bool => v ∈ Q.triangle diag j) ⊆
      Finset.univ.image g := by
    rintro ⟨i,d⟩ m
    obtain ⟨_,x⟩ := Finset.mem_filter.mp m
    rcases h i (halfQuad_subset _ _ _ x) with rfl|rfl
    · exact Finset.mem_image.mpr ⟨(true,d),Finset.mem_univ _,rfl⟩
    exact Finset.mem_image.mpr ⟨(false,d),Finset.mem_univ _,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem all_points (t : Refined Q diag T) :
    ∑ j, (sidePoints t j).card ≤ 4 * t.Extra.ncard := by
  simp only [sidePoints,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _v ∈ t.finite_extra.toFinset, 4 := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      rw [← Finset.card_filter]
      exact few_through (t.finite_extra.mem_toFinset.mp hp)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm,ncard_eq_toFinset_card _ t.finite_extra]


end PolyHex.Prescribed.Unnumbered.Sweep
