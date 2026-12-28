import DoubleHub

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads Incidences Pairing
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

open Classical in
noncomputable def nonContacts (C : Finset (Set X)) : Finset (↥C × ↥C) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ Neighbors p.1 p.2)

theorem missing_pair {A D : ↥C} :
    (A,D) ∈ nonContacts C ↔ A ≠ D ∧ ¬ Neighbors A D := by
  simp [nonContacts]

theorem missing_bound (s : Surface K B) (m : Mesh K B C) :
    7 * C.card + (nonContacts C).card ≤ B.card + C.card * C.card := by
  classical
  obtain ⟨q,Q,l⟩ := s.grid
  obtain ⟨T,_,onto⟩ := l.index m
  obtain ⟨G,r⟩ := T.geometric
  choose idx eq using fun A : ↥C => (onto _).mp A.property
  have inj : Function.Injective idx := by
    intro A D e
    exact Subtype.ext ((eq A).symm.trans ((congrArg T.body e).trans (eq D)))
  obtain ⟨key,one,tag,diag⟩ := labeling G
  let hole : ↥(nonContacts C) → Fin B.card ⊕ (Fin C.card × Fin C.card) :=
    fun p => Sum.inr (idx p.val.1,idx p.val.2)
  have sep (i) (p : ↥(nonContacts C)) : key i ≠ hole p := by
    rcases p with ⟨⟨A,D⟩,hp⟩
    obtain ⟨ne,miss⟩ := missing_pair.mp hp
    intro e
    change key i = Sum.inr (idx A,idx D) at e
    rcases i with u|j
    · have t := tag u
      rw [e] at t
      have f := G.labels.facet u
      rw [t.1,t.2.2,r,r,eq,eq] at f
      exact miss f
    rw [diag] at e
    have h := Sum.inr.inj e
    exact ne (inj ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)))
  have pack : Function.Injective (Sum.elim key hole) := by
    rintro (i|p) (j|q) e
    · exact congrArg Sum.inl (one e)
    · exact (sep i q e).elim
    · exact (sep j p e.symm).elim
    · have h := Sum.inr.inj (show Sum.inr (idx p.val.1,idx p.val.2) = hole q from e)
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (inj (congrArg Prod.fst h))
        (inj (congrArg Prod.snd h))))
  have t := Fintype.card_le_of_injective _ pack
  simp only [PolyHex.Prescribed.Pairing.Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at t
  omega

theorem two_hubs (h : (nonContacts C).card + 2 ≤ C.card) :
    ∃ A D : ↥C, A ≠ D ∧ Hub A ∧ Hub D := by
  classical
  let bad := (nonContacts C).image Prod.fst
  let good := Finset.univ \ bad
  have size : 1 < good.card := by
    have b : bad.card ≤ (nonContacts C).card := Finset.card_image_le
    rw [show good = Finset.univ \ bad from rfl,
      Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_coe]
    omega
  have hub (A) (a : A ∈ good) : Hub A := by
    intro D ne
    by_contra n
    exact (Finset.mem_sdiff.mp a).2 (Finset.mem_image.mpr ⟨(A,D),missing_pair.mpr ⟨ne,n⟩,rfl⟩)
  obtain ⟨A,a,D,d,ne⟩ := Finset.one_lt_card.mp size
  exact ⟨A,D,ne,hub A a,hub D d⟩

end PolyHex.Prescribed.Unnumbered.Lift.Across
