import CoarseMesh
import PeakSideFacets

namespace PolyHex.Prescribed.Unnumbered.Switch
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (δ : Fin F → Bool)

theorem side_half (g : Quad) (d : Bool) (i : Fin 4) :
    ∃ b, segment ℝ (g.v i) (g.v (i+1)) ⊆ halfQuad g d b := by
  let a := fun (s b : Bool) =>
    let x : Fin 4 := if s then 1 else 0
    ![x,if b then x+3 else x+1,x+2]
  have pairs : ∀ s k, ∃ b j h, a s b j = k ∧ a s b h = k+1 := by decide
  obtain ⟨b,j,h,hj,hh⟩ := pairs d i
  have v (k) : halfTriple g d b k = g.v (a d b k) := by fin_cases k <;> rfl
  refine ⟨b,?_⟩
  rw [← half_hull]
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ ⟨j,(v j).trans (congrArg g.v hj)⟩)
    (subset_convexHull ℝ _ ⟨h,(v h).trans (congrArg g.v hh)⟩)

theorem misses (f : Fin F) (i : p.Index) (ne : Sum.inl f ≠ i) :
    ¬ (Q.quad f).body ⊆ p.region i := by
  intro sub
  rcases i with g|j
  · have h : (Q.quad f).body ⊆ (Q.quad g).body := by
      rw [← p.frontier_eq (mem_univ g)]
      exact subset_inter sub (fun x hx => (Q.skin x).mpr ⟨f,hx⟩)
    have eg := Q.meet g f
    rw [inter_eq_self_of_subset_right h] at eg
    apply ne
    exact congrArg Sum.inl (Q.unique (Quad.rigid eg))
  exact p.no_diag f j.val j.property (sub (Q.diag_body diag f))

theorem shared (f : Fin F) (i : p.Index) (ne : Sum.inl f ≠ i) :
    ∃ b, p.region (.inl f) ∩ p.region i ⊆ peak (z f) (Q.triangle δ (f,b)) := by
  have base : (Q.quad f).body ⊆ p.region (.inl f) := peak_base _ _
  have ex := p.meet (.inl f) i
  have on_base : IsExtreme ℝ (Q.quad f).body ((Q.quad f).body ∩ p.region i) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy w hw line
    have k := ex.2 (base hx) (base hy) ⟨base hw.1,hw.2⟩ line
    exact ⟨⟨hx,k.1.2⟩,hy,k.2.2⟩
  obtain ⟨j,side⟩ := (Q.quad f).extreme_in_side ((Q.quad f).convex.inter (p.convex i))
    on_base (fun h => misses p f i ne (h.trans inter_subset_right))
  obtain ⟨b,half⟩ := side_half (Q.quad f) (δ f) j
  refine ⟨b,?_⟩
  have gen := PyramidFaces.generated_by_vertices (S:=insert (z f) (Q.quad f).body)
    ((p.convex (.inl f)).inter (p.convex i)) ex
  rw [gen]
  apply convexHull_mono
  rintro x ⟨(e|m),_,h⟩
  · exact Or.inl e
  exact Or.inr (half (side ⟨m,h⟩))

end PolyHex.Prescribed.Unnumbered.Switch
