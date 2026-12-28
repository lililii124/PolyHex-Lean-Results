import QuadLinks

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p x y : X} {v : Tuple}

theorem Spoke.side_eq (m : Spoke v p x) : ∃ j, side v j = segment ℝ p x := by
  obtain ⟨j,h⟩ := m
  refine ⟨j,?_⟩
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  unfold side
  rw [segment_symm]

theorem spoke_of_segment (n : p ≠ x) (m : ∃ j, side v j = segment ℝ p x) :
    Spoke v p x := by
  obtain ⟨i,h⟩ := m
  refine ⟨i,Set.pair_eq_pair_iff.mpr ?_⟩
  rcases segment_joins n h.symm with e|e
  · exact Or.inl (Prod.mk.inj e)
  exact Or.inr (Prod.mk.inj e)

theorem second_spoke (r : StrictPlanar v) (u : Spoke v p x) :
    ∃ y, x ≠ y ∧ Spoke v p y ∧ ∀ z, x ≠ z → Spoke v p z → z = y := by
  obtain ⟨g,rfl⟩ := r.exists_quad
  obtain ⟨j,rfl,t⟩ := u.location
  have d : g.v (j+1) ≠ g.v (j+3) :=
    g.inj.ne (by fin_cases j <;> decide)
  rcases t with rfl|rfl
  · exact ⟨_,d,(spoke_iff _).mpr (Or.inr rfl),fun _ n h =>
      (((spoke_iff j).mp h).resolve_left n).symm⟩
  exact ⟨_,Ne.symm d,(spoke_iff _).mpr (Or.inl rfl),fun _ n h =>
    (((spoke_iff j).mp h).resolve_right n).symm⟩

theorem link_degree (s : Surface K B) (m : x ∈ adjacent B p) :
    ∃ y z, y ≠ z ∧ ∀ u, Linked B p x u ↔ u = y ∨ u = z := by
  obtain ⟨v,b,h⟩ : ∃ v ∈ B, Spoke v p x := m
  have n : p ≠ x := by
    obtain ⟨g,rfl⟩ := (s.strict _ b).exists_quad
    obtain ⟨j,rfl,f⟩ := h.location
    rcases f with rfl|rfl <;> exact g.inj.ne (by fin_cases j <;> decide)
  obtain ⟨a,k,c,l,d,r⟩ := s.twice (segment ℝ p x) ⟨v,b,h.side_eq⟩
  have ax := spoke_of_segment n ((r a k).mpr (Or.inl rfl))
  have cx := spoke_of_segment n ((r c l).mpr (Or.inr rfl))
  obtain ⟨y,u,t,i⟩ := second_spoke (s.strict _ k) ax
  obtain ⟨z,w,e,j⟩ := second_spoke (s.strict _ l) cx
  refine ⟨y,z,?_,fun a' => ⟨?_,?_⟩⟩
  · intro eq
    subst z
    exact d (spokes_unique s k l ax t u cx.ends.2 e.ends.2)
  · rintro ⟨ne,q,o,f,g⟩
    rcases (r q o).mp f.side_eq with rfl|rfl
    · exact Or.inl (i _ ne g)
    exact Or.inr (j _ ne g)
  rintro (rfl|rfl)
  · exact ⟨u,a,k,ax,t⟩
  exact ⟨w,c,l,cx,e⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
