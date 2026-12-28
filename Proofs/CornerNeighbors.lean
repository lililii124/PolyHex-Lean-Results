import ConeCorner

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

def ListedPoint (B : Finset Tuple) (p : X) : Prop := ∃ u ∈ B, ∃ i, u i = p

theorem ListedPoint.corner (hp : ListedPoint B p) (s : Surface K B)
    {v : Tuple} (b : v ∈ B) (m : p ∈ body v) : ∃ j, v j = p := by
  obtain ⟨u,a,i,rfl⟩ := hp
  by_cases e : v = u
  · exact ⟨i,by rw [e]⟩
  obtain ⟨g,rfl⟩ := (s.strict _ b).exists_quad
  obtain ⟨q,rfl⟩ := (s.strict _ a).exists_quad
  have f := ((contact_iff g (g.convex.inter q.convex)).mp (s.meet _ b _ a e)).1
  change q.v i ∈ range g.v
  exact extremePoints_convexHull_subset (f.extremePoints_subset_extremePoints
    (inter_extremePoints_subset_extremePoints_of_subset inter_subset_right
      ⟨⟨m,(q.corners i).1⟩,q.corners i⟩))

theorem neighbors {v : Tuple} (b : v ∈ B) (j : Fin 4) :
    v (j+1) ∈ adjacent B (v j) ∧ v (j+3) ∈ adjacent B (v j) := by
  refine ⟨⟨v,b,j,rfl⟩,v,b,j+3,?_⟩
  rw [show j+3+1 = j by fin_cases j <;> rfl,pair_comm]

theorem adjacent_finite (B : Finset Tuple) (p : X) : (adjacent B p).Finite := by
  refine (B.finite_toSet.biUnion (fun v _ => finite_range v)).subset ?_
  rintro y ⟨v,b,j,e⟩
  apply mem_biUnion b
  have h : y ∈ ({v j,v (j+1)} : Set X) := e ▸ (show y ∈ ({p,y} : Set X) by simp)
  rcases mem_insert_iff.mp h with l|l
  · exact ⟨_,l.symm⟩
  exact ⟨_,(mem_singleton_iff.mp l).symm⟩

theorem neighbors_half (hp : ListedPoint B p) (s : Surface K B) (L : X →ₗ[ℝ] ℝ)
    (h : ∀ y ∈ adjacent B p, L p ≤ L y) {v : Tuple} (b : v ∈ B)
    (m : p ∈ body v) : ∀ i, L p ≤ L (v i) := by
  obtain ⟨g,rfl⟩ := (s.strict _ b).exists_quad
  obtain ⟨j,rfl⟩ := hp.corner s b m
  obtain ⟨z,a,d⟩ := g.diagonals
  have seg (i : Fin 4) : z ∈ openSegment ℝ (g.v i) (g.v (i+2)) := by
    fin_cases i
    · exact a
    · exact d
    · rw [openSegment_symm]; exact a
    · rw [openSegment_symm]; exact d
  have h₁ := h _ (neighbors b j).1
  have h₃ := h _ (neighbors b j).2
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

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
