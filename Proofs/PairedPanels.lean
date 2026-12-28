import DoubleHub

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads Incidences
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D : ↥C}

theorem six_slots (s : Surface K B) (m : Mesh K B C) (U : ↥C) :
    ∃ S : Fin 6 → Set X, Function.Injective S ∧ ∀ i, Facet U.val (S i) ∧
      (S i ⊆ frontier K ∨ ∃ V : ↥C, U ≠ V ∧ S i = U.val ∩ V.val) := by
  obtain ⟨q,Q,l⟩ := s.grid
  obtain ⟨T,_,onto⟩ := l.index m
  obtain ⟨G,r⟩ := T.geometric
  obtain ⟨i,e⟩ := (onto _).mp U.property
  have a := (r i).trans e
  refine ⟨fun j => (G.side (i,j)).body,?_,?_⟩
  · exact G.labels.distinct i
  intro j
  have f := G.labels.facet (i,j)
  change Facet (G.mesh.cell i).body (G.side (i,j)).body at f
  rw [a] at f
  refine ⟨f,?_⟩
  obtain ⟨b|⟨u,v⟩,h⟩ := has_tag G (i,j)
  · exact Or.inl (fun y hy => (Q.skin y).mpr ⟨b, (show (G.side (i,j)).body = (Q.quad b).body from h).subset hy⟩)
  have t : i = u := h.1
  subst u
  have inc : T.body v ∈ C := (onto _).mpr ⟨v,rfl⟩
  refine Or.inr ⟨⟨_,inc⟩,?_,?_⟩
  · intro same
    exact h.2.1 (T.distinct (e.trans (congrArg Subtype.val same)))
  have q := h.2.2
  rw [a,r] at q
  exact q

/-- Two non-neighbors in a six-cell mesh must each carry at least
two different exterior quadrangles. -/
theorem two_exterior (s : Surface K B) (m : Mesh K B C) (six : C.card = 6)
    (ne : A ≠ D) (miss : ¬ Neighbors A D) :
    ∃ S T, Facet A.val S ∧ Facet A.val T ∧ S ≠ T ∧ S ⊆ frontier K ∧ T ⊆ frontier K := by
  classical
  obtain ⟨S,inj,h⟩ := six_slots s m A
  by_contra n
  have tag (i) : ∃ V : ↥C, (V = A ∧ S i ⊆ frontier K) ∨
      (A ≠ V ∧ S i = A.val ∩ V.val) := by
    rcases (h i).2 with b|⟨V,t⟩
    · exact ⟨A,Or.inl ⟨rfl,b⟩⟩
    exact ⟨V,Or.inr t⟩
  choose f w using tag
  have one : Function.Injective f := by
    intro i j e
    have t := w i
    rw [e] at t
    rcases t with ⟨a,b⟩|⟨a,b⟩ <;> rcases w j with ⟨c,d⟩|⟨c,d⟩
    · by_contra diff
      exact n ⟨_,_,(h i).1,(h j).1,inj.ne diff,b,d⟩
    · exact (c a.symm).elim
    · exact (a c.symm).elim
    · exact inj (b.trans d.symm)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨one,by rw [Fintype.card_fin,Fintype.card_coe,six]⟩
  obtain ⟨i,rfl⟩ := bij.2 D
  rcases w i with k|k
  · exact ne k.1.symm
  apply miss
  unfold Neighbors
  rw [← k.2]
  exact (h i).1

end PolyHex.Prescribed.Unnumbered.Lift.Across
