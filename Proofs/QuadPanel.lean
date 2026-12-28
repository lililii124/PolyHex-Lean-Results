import QuadFrame

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X} {v : Tuple}

theorem panel_side (s : Surface K B) (b : v ∈ B)
    (u : Spoke v p a) (t : Spoke v p c) (r : a ≠ c) (L : Covector)
    (x : 0 ≤ L (a-p)) (y : 0 ≤ L (c-p)) :
    ∀ i, L p ≤ L (v i) := by
  obtain ⟨g,rfl⟩ := (s.strict _ b).exists_quad
  obtain ⟨j,rfl,e⟩ := spokes (g := g) u t r
  have h : ∀ w ∈ ({g.v (j+1),g.v (j+3)} : Set X), L (g.v j) ≤ L w := by
    rw [e]
    rw [map_sub,sub_nonneg] at x y
    intro w m
    rcases mem_insert_iff.mp m with f|f
    · exact f.symm ▸ x
    exact (mem_singleton_iff.mp f).symm ▸ y
  obtain ⟨z,a,d⟩ := g.diagonals
  have seg (i : Fin 4) : z ∈ openSegment ℝ (g.v i) (g.v (i+2)) := by
    fin_cases i
    · exact a
    · exact d
    · rw [openSegment_symm]; exact a
    · rw [openSegment_symm]; exact d
  have h₁ := h (g.v (j+1)) (by simp)
  have h₃ := h (g.v (j+3)) (by simp)
  have h₂ : L (g.v j) ≤ L (g.v (j+2)) := by
    have t := seg (j+1)
    rw [show j+1+2 = j+3 by fin_cases j <;> rfl] at t
    have e : L (g.v j) ≤ L z := (convex_halfSpace_ge L.isLinear (L (g.v j))).openSegment_subset h₁ h₃ t
    obtain ⟨r,u,_,hu,rs,rfl⟩ := seg j
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
    apply le_of_mul_le_mul_left _ hu
    linarith only [e,congrArg (fun x => x * L (g.v j)) rs]
  intro i
  have cases : ∀ i j : Fin 4, i = j ∨ i = j+1 ∨ i = j+2 ∨ i = j+3 := by decide
  rcases cases i j with rfl|rfl|rfl|rfl
  · exact le_rfl
  · exact h₁
  · exact h₂
  · exact h₃

theorem RingAt.order (r : RingAt B p a b c d) (s : Surface K B) (hp : ListedPoint B p)
    (m : v ∈ B) (q : p ∈ body v) :
    ∃ x y, (x = a ∨ x = c) ∧ (y = b ∨ y = d) ∧ x ≠ y ∧ Spoke v p x ∧ Spoke v p y := by
  obtain ⟨g,rfl⟩ := (s.strict _ m).exists_quad
  obtain ⟨i,rfl⟩ := hp.corner s m q
  have x : Spoke g.v (g.v i) (g.v (i+1)) := (spoke_iff i).mpr (Or.inl rfl)
  have y : Spoke g.v (g.v i) (g.v (i+3)) := (spoke_iff i).mpr (Or.inr rfl)
  have ne := g.inj.ne (show i+1 ≠ i+3 by fin_cases i <;> decide)
  rcases r.sides (show Linked B (g.v i) (g.v (i+1)) (g.v (i+3)) from
      ⟨ne,_,m,x,y⟩) with u|u
  · exact ⟨_,_,u.1,u.2,ne,x,y⟩
  exact ⟨_,_,u.1,u.2,Ne.symm ne,y,x⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
