import QuadDegree

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X}

/-- Opposite neighbors of a four-valent vertex are paired in the two
sets {a,c} and {b,d}. Every incident panel joins different sets. -/
structure RingAt (B : Finset Tuple) (p a b c d : X) : Prop where
  cover : ∀ y ∈ adjacent B p, y = a ∨ y = b ∨ y = c ∨ y = d
  ac : a ≠ c
  bd : b ≠ d
  skip : ¬ Linked B p a c
  avoid : ¬ Linked B p b d
  ab : Linked B p a b
  cb : Linked B p c b
  cd : Linked B p c d
  ad : Linked B p a d

theorem RingAt.turn (r : RingAt B p a b c d) : RingAt B p b c d a := by
  refine ⟨?_,r.bd,r.ac.symm,r.avoid,fun m => r.skip m.swap,r.cb.swap,r.cd.swap,r.ad.swap,r.ab.swap⟩
  intro y t
  rcases r.cover y t with e|e|e|e
  · exact Or.inr (Or.inr (Or.inr e))
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr (Or.inl e))

theorem link_pair (s : Surface K B) (h : Linked B p a b) (k : Linked B p a d)
    (n : b ≠ d) (g : Linked B p a c) : c = b ∨ c = d := by
  obtain ⟨x,y,_,t⟩ := link_degree s h.first
  rcases (t _).mp h with e|e <;> rcases (t _).mp k with f|f
  · exact (n (e.trans f.symm)).elim
  · rw [e,f]; exact (t c).mp g
  · rw [e,f]; exact ((t c).mp g).symm
  exact (n (e.trans f.symm)).elim

theorem complete_ring (s : Surface K B)
    (cover : ∀ y ∈ adjacent B p, y = a ∨ y = b ∨ y = c ∨ y = d)
    (m : c ∈ adjacent B p) (ac : a ≠ c) (bd : b ≠ d)
    (skip : ¬ Linked B p a c) (ab : Linked B p a b) (ad : Linked B p a d) :
    RingAt B p a b c d := by
  obtain ⟨x,y,n,t⟩ := link_degree s m
  have only (u) (h : Linked B p c u) : u = b ∨ u = d := by
    rcases cover _ h.swap.first with rfl|e|e|e
    · exact (skip h.swap).elim
    · exact Or.inl e
    · exact (h.1 e.symm).elim
    exact Or.inr e
  have both : Linked B p c b ∧ Linked B p c d := by
    rw [t,t]
    rcases only x ((t _).mpr (Or.inl rfl)) with e|e <;>
      rcases only y ((t _).mpr (Or.inr rfl)) with f|f
    · exact (n (e.trans f.symm)).elim
    · exact ⟨Or.inl e.symm,Or.inr f.symm⟩
    · exact ⟨Or.inr f.symm,Or.inl e.symm⟩
    exact (n (e.trans f.symm)).elim
  refine ⟨cover,ac,bd,skip,?_,ab,both.1,both.2,ad⟩
  intro u
  exact (link_pair s ab.swap both.1.swap ac u).elim (Ne.symm ad.1) (Ne.symm both.2.1)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
