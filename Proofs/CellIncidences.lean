import Bicuboid

namespace PolyHex.Prescribed.Unnumbered.Incidences
open Set Cubical BoundaryQuads Pairing
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {F q H : ℕ} {Q : Grid K F q} (G : Geometric Q H)

def Tag (p : Place H) : Fin F ⊕ (Fin H × Fin H) → Prop
  | .inl f => (G.side p).body = (Q.quad f).body
  | .inr (i,j) => p.1 = i ∧ i ≠ j ∧
    (G.side p).body = (G.mesh.cell i).body ∩ (G.mesh.cell j).body

theorem has_tag (p : Place H) : ∃ t, Tag G p t := by
  by_cases b : ∃ f, (G.side p).body = (Q.quad f).body
  · obtain ⟨f,h⟩ := b
    exact ⟨.inl f,h⟩
  obtain ⟨r,⟨ne,e⟩,_⟩ := G.all_pairs.inner p (fun f h => b ⟨f,h⟩)
  have diff : p.1 ≠ r.1 := fun h => ne (G.labels.place h.symm e)
  have f := G.labels.facet p
  have inc : (G.side p).body ⊆ (G.mesh.cell p.1).body ∩ (G.mesh.cell r.1).body :=
    subset_inter f.1.2.2.2.1 (e.symm.subset.trans (G.labels.facet r).1.2.2.2.1)
  refine ⟨.inr (p.1,r.1),rfl,diff,f.2 _ ?_ inc⟩
  refine ⟨f.1.1.mono inc,?_,(G.mesh.cell p.1).convex.inter (G.mesh.cell r.1).convex,
    G.mesh.meet _ _⟩
  intro eq
  obtain ⟨x,hx⟩ := G.regular.full p.1
  exact diff (FacetGeometry.interior_private G.regular hx (eq.symm.subset (interior_subset hx)).2)

theorem tag_unique (p r : Place H) (t) (u : Tag G p t) (v : Tag G r t) : p = r := by
  rcases t with i|⟨i,j⟩
  · exact (G.all_pairs.outer i).unique u v
  exact G.labels.place (u.1.trans v.1.symm) (u.2.2.trans v.2.2.symm)

/-- Each exterior facet has one slot. Distinct cells share at most one full facet.
    The diagonal pairs are reserved to count the H extra terms on the left. -/
theorem labeling : ∃ key : Place H ⊕ Fin H → Fin F ⊕ (Fin H × Fin H),
    Function.Injective key ∧ (∀ p, Tag G p (key (.inl p))) ∧ ∀ i, key (.inr i) = .inr (i,i) := by
  classical
  choose tag ok using has_tag G
  let key : Place H ⊕ Fin H → Fin F ⊕ (Fin H × Fin H) :=
    Sum.elim tag (fun i => .inr (i,i))
  have off (p : Place H) (i : Fin H) : tag p ≠ .inr (i,i) := by
    intro e
    have h := ok p
    rw [e] at h
    exact h.2.1 rfl
  have inj : Function.Injective key := by
    rintro (p|i) (r|j) eq
    · have e : tag p = tag r := eq
      exact congrArg Sum.inl (tag_unique G p r _ (ok p) (e.symm ▸ ok r))
    · exact (off p j eq).elim
    · exact (off r i eq.symm).elim
    · have same : (i,i) = (j,j) := Sum.inr.inj eq
      exact congrArg Sum.inr (congrArg Prod.fst same)
  exact ⟨key,inj,ok,fun _ => rfl⟩

include G in
theorem geometric_count : 7 * H ≤ F + H * H := by
  obtain ⟨key,inj,_⟩ := labeling G
  have k := Fintype.card_le_of_injective key inj
  simp only [Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at k
  omega

theorem capacity (s : Surface K B) (m : Mesh K B C) :
    7 * C.card ≤ B.card + C.card * C.card := by
  obtain ⟨q,Q,l⟩ := s.grid
  obtain ⟨L,_,_⟩ := l.index m
  obtain ⟨R,_⟩ := L.geometric
  exact geometric_count R

theorem gap (s : Surface K B) (p : Bicuboid B) (m : Mesh K B C) :
    C.card ≤ 2 ∨ 5 ≤ C.card := by
  have h := capacity s m
  rw [bicuboid_card p] at h
  by_cases a : C.card ≤ 2
  · exact Or.inl a
  refine Or.inr (by_contra fun miss => ?_)
  rcases (show C.card = 3 ∨ C.card = 4 by omega) with x|x <;> rw [x] at h <;> omega

end PolyHex.Prescribed.Unnumbered.Incidences
