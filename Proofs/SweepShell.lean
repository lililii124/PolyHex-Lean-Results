import SweepRefill

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

open scoped Classical
variable {n U : ℕ} {p : t.Retile v n}

abbrev InStar (t : Refined Q diag T) (v : X) :=
  {i : Fin T // v ∈ Tet (t.vertices i)}
abbrev OutStar (t : Refined Q diag T) (v : X) :=
  {i : Fin T // v ∉ Tet (t.vertices i)}

abbrev Ticket (t : Refined Q diag T) (v : X) :=
  InStar t v ⊕ (Refined.Through Q diag v × ↥(mates t v) × Bool)

theorem count_tickets (hv : v ∈ t.Extra) (small : (mates t v).card ≤ 512) :
    Fintype.card (Ticket t v) ≤ Fintype.card (InStar t v) + 4096 := by
  have a : Fintype.card (Refined.Through Q diag v) ≤ 4 := by
    unfold Refined.Through
    rw [Fintype.card_subtype]
    exact few_through hv
  unfold Ticket
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  exact Nat.add_le_add_left (Nat.mul_le_mul a (Nat.mul_le_mul_right 2 small)) _

theorem shell_cost (hv : v ∈ t.Extra) (small : (mates t v).card ≤ 512)
    (pieces : t.Patches v) (g : p.shell.Filling) (s : Refined Q diag U)
    (cone : ∀ i, ∃ k, Tet (s.vertices k) = Tet (g.vertices i))
    (list : ∀ E, (∃ i, Tri (p.shell.vertices i) = E) ↔
      (∃ i a, t.vertices i a = v ∧ opposite (t.vertices i) a = E) ∨
      ∃ j k, Tri ((pieces j).vertices k) = E) :
    n ≤ Fintype.card (InStar t v) + 4096 := by
  choose f e using cone
  let D := fun j : Refined.Through Q diag v =>
    Classical.choice (side_chart Q diag j.val (mates t v).finite_toSet)
  let A := fun i => Tri (p.shell.vertices i)
  let Pay : Fin n → Ticket t v → Prop := fun i key => match key with
    | .inl k => ∃ a, t.vertices k.val a = v ∧ opposite (t.vertices k.val) a = A i
    | .inr (j,x,b) => (D j).Hits x.val b (Tet (g.vertices i)) ∧
        ∀ l, (D j).Hits x.val b (Tet (g.vertices l)) → A i ⊆ A l
  have available (i : Fin n) : ∃ key, Pay i key := by
    rcases (list (A i)).mp ⟨i,rfl⟩ with ⟨k,a,d,u⟩|⟨j,k,u⟩
    · have hit : v ∈ Tet (t.vertices k) := subset_convexHull ℝ _ ⟨a,d⟩
      exact ⟨.inl ⟨k,hit⟩,a,d,u⟩
    obtain ⟨q,r⟩ := patch_data hv pieces j k (p.shell.independent i) u.symm
    obtain ⟨x,b,h,m⟩ := mark g f e (D j) i q r
    exact ⟨.inr (j,x,b),h,m⟩
  have unique : ∀ i l key, Pay i key → Pay l key → i = l := by
    rintro i l (k|⟨j,x,b⟩)
    · rintro ⟨a,d,u⟩ ⟨a',d',u'⟩
      have eq := (t.independent k.val).injective (d.trans d'.symm)
      subst a'
      exact p.shell.nodup (u.symm.trans u')
    rintro ⟨h,m⟩ ⟨u,w⟩
    exact p.shell.nodup (Subset.antisymm (m l u) (w i h))
  choose key pay using available
  have inj : Function.Injective key := fun i l eq => unique i l _ (pay i) (by rw [eq]; exact pay l)
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective key inj).trans (count_tickets hv small)

end PolyHex.Prescribed.Unnumbered.Sweep
