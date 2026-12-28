import SwitchMeet
import CompatibleRefinement

namespace PolyHex.Prescribed.Unnumbered.Switch
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (δ : Fin F → Bool)

theorem old_or_corner (a : Key p) (k : Fin 4) :
    (∃ i j, verts p δ a k = r.vertices i j) ∨
    (∃ f, verts p δ a k = z f) ∨
    (∃ f j, verts p δ a k = (Q.quad f).v j) := by
  rcases a with ⟨f,b⟩|i
  · right
    have h : verts p δ (.inl (f,b)) k ∈ range (rays Q δ z (f,b)) := mem_range_self k
    rw [rays,Fin.range_cons] at h
    rcases h with e|m
    · exact Or.inl ⟨f,e⟩
    obtain ⟨j,hj⟩ := half_vertices _ _ _ m
    exact Or.inr ⟨f,j,hj.symm⟩
  exact Or.inl ⟨i.val,k,rfl⟩

theorem permutation : Nonempty (Fin U ≃ Key p) := by
  classical
  have k : Nat.card (Key p) = U := by
    rw [Key,Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_fin]
    have l := p.leftover_count
    omega
  rw [Nat.card_eq_fintype_card] at k
  exact ⟨(Fintype.equivFinOfCardEq k).symm⟩

include p in
theorem rebuild (d : Domain K) :
    ∃ t : Compatible Q δ U, Q.Rational → r.Rational → t.Rational := by
  obtain ⟨e⟩ := permutation p
  let s : Refined Q δ U := {
    vertices := verts p δ ∘ e
    independent := fun _ => rank p δ _
    nodup := (nodup p δ).comp e.injective
    cover := fun x => by
      rw [cover p δ]
      constructor
      · rintro ⟨a,h⟩
        obtain ⟨i,rfl⟩ := e.surjective a
        exact ⟨i,h⟩
      rintro ⟨i,h⟩
      exact ⟨e i,h⟩
    contact := fun _ _ => contact p δ _ _
    trace := fun _ _ => trace p δ _ _ }
  have empty : s.Extra = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x,i,k,eq,m,miss⟩
    change verts p δ (e i) k = x at eq
    rcases old_or_corner p δ (e i) k with ⟨j,h,u⟩|⟨f,u⟩|⟨f,j,u⟩
    · have mem : x ∈ r.toRefined.Extra := ⟨j,h,u.symm.trans eq,m,miss⟩
      rw [r.empty_extra] at mem
      exact mem
    · exact m.2 ((u.symm.trans eq) ▸ p.inside f (mem_univ _))
    exact miss f j (u.symm.trans eq)
  refine ⟨s.compatible d (s.clean_of_empty empty),fun qrat rrat i k => ?_⟩
  change RationalPoint (verts p δ (e i) k)
  rcases old_or_corner p δ (e i) k with ⟨j,h,u⟩|⟨f,u⟩|⟨f,j,u⟩
  · rw [u]
    exact rrat j h
  · rw [u]
    exact p.rational f (mem_univ _)
  rw [u]
  exact qrat f j

end PolyHex.Prescribed.Unnumbered.Switch
