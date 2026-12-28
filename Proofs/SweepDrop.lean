import SweepShell

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

open scoped Classical
variable {n U : ℕ} {p : t.Retile v n}

theorem splice_cost (s : Refined Q diag U) (g : p.shell.Filling)
    (small : n ≤ Fintype.card (InStar t v) + 4096)
    (list : ∀ E, (∃ j, Tet (s.vertices j) = E) ↔
       (∃ i, Tet (g.vertices i) = E) ∨
       (∃ i, v ∉ Tet (t.vertices i) ∧ Tet (t.vertices i) = E)) :
    U ≤ T + 4096 := by
  let A : Fin n ⊕ OutStar t v → Set X :=
    Sum.elim (fun i => Tet (g.vertices i)) (fun i => Tet (t.vertices i.val))
  have hit (j) : ∃ i, A i = Tet (s.vertices j) := by
    rcases (list _).mp ⟨j,rfl⟩ with ⟨i,u⟩|⟨i,h,u⟩
    · exact ⟨.inl i,u⟩
    exact ⟨.inr ⟨i,h⟩,u⟩
  choose f e using hit
  have inj : Function.Injective f := fun i j eq =>
    s.nodup ((e i).symm.trans ((congrArg A eq).trans (e j)))
  have h := Fintype.card_le_of_injective f inj
  have b : Fintype.card (InStar t v) ≤ T := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun i : InStar t v => i.val) Subtype.val_injective
  have count : Fintype.card (OutStar t v) = T - Fintype.card (InStar t v) := by
    unfold OutStar InStar
    rw [Fintype.card_subtype_compl,Fintype.card_fin]
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,count] at h
  omega

theorem remove_one (d : Domain K) (hv : v ∈ t.Extra) (small : (mates t v).card ≤ 512) :
    ∃ U, ∃ s : Refined Q diag U, s.Extra ⊆ t.Extra \ {v} ∧
      (t.Rational → s.Rational) ∧ U ≤ T + 4096 := by
  let pieces : t.Patches v :=
    fun j => Classical.choice (t.planar_patch planar_removal hv j.property)
  obtain ⟨n,p,a⟩ := Refined.patches_indexed hv pieces
  obtain ⟨g⟩ := p.shell.fill (t.star_compact v) (t.extra_kernel d hv)
  obtain ⟨U,s,sub,rat,b⟩ := p.splice_at hv g
  have cone (i) : ∃ k, Tet (s.vertices k) = Tet (g.vertices i) :=
    (b _).mpr (.inl ⟨i,rfl⟩)
  have h := shell_cost hv small pieces g s cone a
  exact ⟨U,s,sub,rat,splice_cost s g h b⟩

theorem step (t : Refined Q diag T) (d : Domain K) (ne : t.Extra.Nonempty) :
    ∃ U, ∃ s : Refined Q diag U, s.Extra.ncard < t.Extra.ncard ∧
      (t.Rational → s.Rational) ∧ U ≤ T + 4096 := by
  obtain ⟨v,hv,small⟩ := few_mates t ne
  obtain ⟨U,s,sub,rat,b⟩ := remove_one d hv small
  have strict : s.Extra ⊂ t.Extra :=
    ⟨sub.trans diff_subset,fun h => (sub (h hv)).2 rfl⟩
  exact ⟨U,s,ncard_lt_ncard strict t.finite_extra,rat,b⟩

end PolyHex.Prescribed.Unnumbered.Sweep
