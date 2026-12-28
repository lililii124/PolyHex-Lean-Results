import SweepDrop
import CompatibleRefinement
import SweepProblem

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

theorem finish (t : Refined Q diag T) (d : Domain K) :
    ∃ U, ∃ r : Compatible Q diag U, (t.Rational → r.Rational) ∧
      U ≤ T + 4096 * t.Extra.ncard := by
  generalize hn : t.Extra.ncard = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases t.Extra.eq_empty_or_nonempty with empty | ne
    · exact ⟨T,t.compatible d (t.clean_of_empty empty),fun r => r,Nat.le_add_right _ _⟩
    obtain ⟨U,s,lt,rat,b⟩ := step t d ne
    rw [hn] at lt
    obtain ⟨V,u,ru,c⟩ := ih _ lt s rfl
    exact ⟨V,u,ru ∘ rat,by omega⟩

theorem extra_cost (t : Refined Q diag T) : t.Extra.ncard ≤ 4 * T := by
  let f := fun p : Fin T × Fin 4 => t.vertices p.1 p.2
  have sub : t.Extra ⊆ range f := by
    rintro x ⟨i,a,h,_⟩
    exact ⟨(i,a),h⟩
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    (ncard_le_ncard sub (finite_range f)).trans (range_cost f)

/-- No original triangle is subdivided in the result. Each intermediate
step is a refinement of the very same prescribed triangles. -/
theorem linear (t : Refined Q diag T) (d : Domain K) :
    ∃ U, ∃ r : Compatible Q diag U, (t.Rational → r.Rational) ∧ U ≤ 16385 * T := by
  obtain ⟨U,r,h,b⟩ := finish t d
  have x := extra_cost t
  exact ⟨U,r,h,by omega⟩

theorem first (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ T, ∃ t : Refined Q diag T, t.Extra = ∅ := by
  obtain ⟨T,r,_⟩ := fixed_boundary d Q diag
  exact ⟨T,r.toRefined,r.empty_extra⟩

end PolyHex.Prescribed.Unnumbered.Sweep
