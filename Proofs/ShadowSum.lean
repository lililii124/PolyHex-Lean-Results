import ShadowBalance

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Planes
variable {p : Apex Q} (P : Planes p) {x : X}

theorem split (simple : Simple P.L P.d x) (f) :
    bit (x ∈ frontier (p.cell f)) = bit (x ∈ (Q.quad f).body) +
      ∑ j : Fin 4, bit (x ∈ p.tile (f,some j)) := by
  by_cases a : x ∈ (Q.quad f).body
  · have t : x ∈ p.tile (f,none) := a
    have n (j) : x ∉ p.tile (f,some j) := fun h => Option.noConfusion (P.single simple t h)
    rw [bit_of a,bit_of (p.outer f _ t),Finset.sum_eq_zero (fun j _ => bit_not (n j)),add_zero]
  rw [bit_not a,zero_add]
  by_cases h : x ∈ frontier (p.cell f)
  · rw [bit_of h]
    obtain ⟨_|j,k⟩ := p.skin f h
    · exact (a k).elim
    rw [Finset.sum_eq_single j]
    · exact (bit_of k).symm
    · intro i _ ne
      exact bit_not (fun e => ne (Option.some.inj (P.single simple e k)))
    · simp
  rw [bit_not h]
  exact (Finset.sum_eq_zero fun j _ => bit_not (fun e => h (p.outer _ _ e))).symm

theorem jump (simple : Simple P.L P.d x) :
    ∑ f, bit (x ∈ frontier (p.cell f)) = bit (x ∈ frontier K) := by
  have cancel := sides_cancel Q (fun e => bit (x ∈ peak p.a (Q.edge e)))
  simp_rw [P.split simple,p.edge]
  rw [Finset.sum_add_distrib,cancel,add_zero]
  by_cases h : x ∈ frontier K
  · obtain ⟨f,m⟩ := (Q.skin x).mp h
    have t : x ∈ p.tile (f,none) := m
    have n (j) : x ∉ p.tile (f,some j) := fun k => Option.noConfusion (P.single simple t k)
    rw [Finset.sum_eq_single f]
    · rw [bit_of h,bit_of m]
    · intro g _ ne
      exact bit_not (fun e => ne (p.base_unique f m n e))
    · simp
  rw [bit_not h]
  exact Finset.sum_eq_zero fun f _ => bit_not (fun e => h ((Q.skin x).mpr ⟨f,e⟩))

end Planes

end PolyHex.Prescribed.Unnumbered.PL.Winding
