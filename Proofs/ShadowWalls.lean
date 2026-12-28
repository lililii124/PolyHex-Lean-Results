import ShadowFaces

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

/-- Each occurrence has a containing plane that misses a point
of every other facet of the same pyramid. -/
theorem separators (g : Quad) (a : X) (h : (interior (peak a g.body)).Nonempty) (j : Slot) :
    ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ), L ≠ 0 ∧ (∀ x ∈ patch g a j, L x = d) ∧
      ∀ k, j ≠ k → ∃ x ∈ patch g a k, L x ≠ d := by
  obtain ⟨N,b,hi,base⟩ := g.peak_height h
  cases j with
  | none =>
    have nz : N ≠ 0 := by
      intro n
      have v := base _ (g.corners 0).1
      rw [n] at hi v
      exact hi.ne v.symm
    refine ⟨N,b,nz,base,?_⟩
    rintro (_|k) ne
    · exact (ne rfl).elim
    exact ⟨a,subset_convexHull ℝ _ (mem_insert _ _),hi.ne'⟩
  | some j =>
    obtain ⟨L,onEdge,away⟩ := Radial.edge_plane g a (-N)
      (a := -b) (fun i => congrArg Neg.neg (base _ (g.corners i).1)) (neg_lt_neg hi) j
    have pos := away (j+2) ((by decide : ∀ i : Fin 4, ¬ (i+2 = i ∨ i+2 = i+1)) j)
    have nz : L ≠ 0 := by
      rintro eq
      rw [eq] at pos
      exact lt_irrefl _ pos
    refine ⟨L,L a,nz,?_,?_⟩
    · let A := {x | L x = L a}
      have cv : Convex ℝ A := convex_hyperplane L.isLinear _
      have line : segment ℝ (g.v j) (g.v (j+1)) ⊆ A :=
        cv.segment_subset (onEdge _ (.inl rfl)) (onEdge _ (.inr rfl))
      exact fun _ x => convexHull_min (insert_subset (show a ∈ A from rfl) line) cv x
    rintro (_|k) ne
    · exact ⟨_,(g.corners (j+2)).1,pos.ne'⟩
    have diff : j ≠ k := fun eq => ne (congrArg some eq)
    rcases (by decide : ∀ i l : Fin 4, i ≠ l →
      ¬(l = i ∨ l = i+1) ∨ ¬(l+1 = i ∨ l+1 = i+1)) j k diff with e|e
    · exact ⟨_,peak_base _ _ (left_mem_segment ℝ (g.v k) (g.v (k+1))),(away k e).ne'⟩
    · exact ⟨_,peak_base _ _ (right_mem_segment ℝ (g.v k) (g.v (k+1))),(away _ e).ne'⟩

structure Planes (p : Apex Q) where
  L : Fin F × Slot → X →ₗ[ℝ] ℝ
  d : Fin F × Slot → ℝ
  nz : ∀ i, L i ≠ 0
  flat : ∀ i, ∀ x ∈ p.tile i, L i x = d i
  distinct : ∀ i, ∀ k, i.2 ≠ k → ∃ x ∈ p.tile (i.1,k), L i x ≠ d i

theorem planes (p : Apex Q) : Nonempty (Planes p) := by
  choose L d nz flat diff using fun i : Fin F × Slot =>
    separators (Q.quad i.1) p.a (p.full i.1) i.2
  exact ⟨L,d,nz,flat,diff⟩

end PolyHex.Prescribed.Unnumbered.PL.Winding
