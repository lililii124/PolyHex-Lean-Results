import InitialGrid

namespace PolyHex.Prescribed.Unnumbered.OrderedCut
open Set Cubical CutGrid PlaneCut HullVertices
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable (P : Planes Q diag)

theorem radial (D : Domain K) (p : P.Keys) :
    FlagContact.Chain center (P.Region p.1.val) p.2.val :=
  FlagContact.centered_chain ((P.decomposition D).compact _ p.1.property)
    (cell_convex _ _ _) (finite_extreme _ _ _) p.2.property

theorem tight_face (D : Domain K) (p : P.Keys) (k : Fin 4) (i : Index F)
    (a : P.form i (P.points p k) = P.offset i) :
    ∀ y ∈ p.2.val k, P.form i y = P.offset i := by
  have u := radial P D p
  intro y hy
  rcases (u.radial k).extend y hy with rfl|⟨z,hz,l⟩
  · exact a
  have b := (u.extreme k).1
  exact ((cell_extreme P.form P.offset p.1.val i).2 (b hy) (b hz)
    ⟨b (u.radial k).member,a⟩ l).1.2

theorem wall (D : Domain K) (p : P.Keys) (k : Fin 3) :
    ∃ i : Index F,
      level P.offset p.1.val i < normal P.form p.1.val i (P.points p k.castSucc) ∧
      ∀ j, k.castSucc < j → normal P.form p.1.val i (P.points p j) = level P.offset p.1.val i := by
  have u := radial P D p
  have h (j) : P.points p j ∈ p.2.val j := (u.radial j).member
  have b (j) : P.points p j ∈ P.Region p.1.val := (u.extreme j).1 (h j)
  have nextval : k.succ.val = k.castSucc.val + 1 := rfl
  have dec := u.strict k.castSucc k.succ (by omega)
  obtain ⟨y,hy,no⟩ := Set.not_subset.mp dec.2
  have miss : ¬ tight P.form P.offset (P.points p k.succ) ⊆ tight P.form P.offset y := by
    intro sub
    obtain ⟨t,ht,st⟩ := extend_at P.form P.offset (b k.succ) sub
    exact no ((u.extreme k.succ).2 ((u.extreme k.castSucc).1 hy) st (h k.succ)
      (extend_segment _ _ ht)).1
  obtain ⟨i,hi,ny⟩ := Set.not_subset.mp miss
  refine ⟨i,lt_of_le_of_ne (b k.castSucc i) ?_,fun j l => ?_⟩
  · intro eq
    exact ny (tight_face P D p k.castSucc i ((on_plane _ _ _ _ _).mp eq.symm) y hy)
  apply (on_plane _ _ _ _ _).mpr
  apply tight_face P D p k.succ i hi
  rcases eq_or_lt_of_le (show k.succ ≤ j by omega) with eq|lt
  · rw [eq]
    exact h j
  exact (u.strict k.succ j lt).1 (h j)

end PolyHex.Prescribed.Unnumbered.OrderedCut
