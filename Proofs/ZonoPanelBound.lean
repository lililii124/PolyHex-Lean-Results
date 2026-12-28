import ZonoPairForm

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
open scoped Classical
variable {n : ℕ} (D : Data n) {B : Finset Tuple}

/-- Every unordered pair of generators has two distinct supporting panels.
A single panel cannot account for different unordered pairs. -/
theorem panels (a : Admissible D.solid B) :
    Nat.choose n 2 * 2 ≤ B.card := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard 2
  have h (T : S) : T.val.card = 2 := (Finset.mem_powersetCard.mp T.property).2
  choose L u k p using fun T => D.pair_form (h T)
  let R (x : S × Bool) := if x.2 then L x.1 else - L x.1
  have nz (x) : R x ≠ 0 := by
    unfold R
    split
    · exact u _
    exact neg_ne_zero.mpr (u _)
  have keys (x) : D.zeros (R x) = x.1.val := by
    unfold R
    split
    · exact k _
    rw [← k x.1]
    ext i
    simp only [D.zero_iff,LinearMap.neg_apply,neg_eq_zero]
  have rep (x) : ∃ v : B, peak (R x) D.solid ⊆ body v.val := by
    obtain ⟨q,b,l,_⟩ := in_panel a (nz x)
    exact ⟨⟨q.v,b⟩,l⟩
  choose J t using rep
  have inj : Function.Injective J := by
    intro x y e
    obtain ⟨Q,b,g⟩ := D.panel_peak a (J x).property
    have jx : peak (R x) D.solid ⊆ peak Q D.solid := (t x).trans g.subset
    have jy : peak (R y) D.solid ⊆ peak Q D.solid := (t y).trans (by simpa only [← e] using g.subset)
    have arg (z) (l : peak (R z) D.solid ⊆ peak Q D.solid) :
        z.1.val = D.zeros Q :=
      Finset.eq_of_subset_of_card_le (by
        rw [← keys z]
        exact D.common_zero a.1.connected.nonempty a.1.compact l)
        ((D.two_zeros b).trans_eq (h _).symm)
    have eq : x.1 = y.1 := Subtype.ext ((arg _ jx).trans (arg _ jy).symm)
    have d := p x.1 Q (fun i h => by rw [← arg x jx]; exact h)
    obtain ⟨T,c⟩ := x
    obtain ⟨U,f⟩ := y
    change T = U at eq
    subst U
    cases c <;> cases f
    · rfl
    · exact (D.opposite a.1 (u T) b d jy jx).elim
    · exact (D.opposite a.1 (u T) b d jx jy).elim
    rfl
  simpa [S,Finset.card_powersetCard] using Fintype.card_le_of_injective _ inj

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
