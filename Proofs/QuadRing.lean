import QuadOpposite

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X}

theorem ring_at (s : Surface K B) (e : (adjacent B p).ncard = 4) :
    ∃ a b c d, RingAt B p a b c d := by
  classical
  obtain ⟨a,m⟩ := nonempty_of_ncard_ne_zero (show (adjacent B p).ncard ≠ 0 by omega)
  obtain ⟨b,d,n,h⟩ := link_degree s m
  have ab := (h _).mpr (Or.inl rfl)
  have ad := (h _).mpr (Or.inr rfl)
  let T : Finset X := {a,b,d}
  have t : T.card = 3 := by simp [T,ab.1,ad.1,n]
  obtain ⟨c,l,z⟩ : ∃ c ∈ adjacent B p, c ∉ T := by
    by_contra! q
    have u : adjacent B p ⊆ (↑T : Set X) := fun x hx => q x hx
    have k := ncard_le_ncard u (Finset.finite_toSet T)
    rw [ncard_coe_Finset,e,t] at k
    omega
  simp only [T,Finset.mem_insert,Finset.mem_singleton,not_or] at z
  have o : ¬ Linked B p a c := fun r => ((h c).mp r).elim z.2.1 z.2.2
  refine ⟨a,b,c,d,complete_ring s ?_ l (Ne.symm z.1) n o ab ad⟩
  let S : Finset X := {a,b,c,d}
  have u : (↑S : Set X) ⊆ adjacent B p := by
    intro y w
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl
    · exact m
    · exact ab.swap.first
    · exact l
    exact ad.swap.first
  have g : S.card = 4 := by simp [S,ab.1,ad.1,n,(Ne.symm z.1),(Ne.symm z.2.1),z.2.2]
  have q := Set.eq_of_subset_of_ncard_le u
    (show (adjacent B p).ncard ≤ (↑S : Set X).ncard by rw [e,ncard_coe_Finset,g])
    (adjacent_finite _ _)
  intro y w
  simpa only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using q.symm.subset w

theorem RingAt.sides (r : RingAt B p a b c d) {x y}
    (m : Linked B p x y) :
    ((x = a ∨ x = c) ∧ (y = b ∨ y = d)) ∨ ((y = a ∨ y = c) ∧ (x = b ∨ x = d)) := by
  have i := r.cover _ m.first
  have j := r.cover _ m.swap.first
  have ac (h : x = a ∨ x = c) (g : y = a ∨ y = c) : False := by
    rcases h with rfl|rfl <;> rcases g with f|f
    · exact m.1 f.symm
    · exact r.skip (f ▸ m)
    · exact r.skip (f ▸ m.swap)
    exact m.1 f.symm
  have bd (h : x = b ∨ x = d) (g : y = b ∨ y = d) : False := by
    rcases h with rfl|rfl <;> rcases g with f|f
    · exact m.1 f.symm
    · exact r.avoid (f ▸ m)
    · exact r.avoid (f ▸ m.swap)
    exact m.1 f.symm
  tauto

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
