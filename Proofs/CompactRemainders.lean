import CompactFrames
import ResidualTemplates
import ChildTets

namespace PolyHex.Prescribed.Unnumbered.SJ.ChartFamily
open Set Cubical LocalScheme
open Projection (H F PositiveOn)
variable {K : Set X} (C : ChartFamily K)

theorem covered {n : ℕ} {R : Set X} (L : TetCover n R) (sub : R ⊆ K) :
    ∃ T, Tets T ∧ ∀ (z : Zoom) (e : H ≃ₗ[ℝ] H), PositiveOn e.toLinearMap K →
      C.Contains z e.toLinearMap → ∀ j, z.apply ∘ (F e.toLinearMap ∘ L.v j) ∈ T := by
  let g (j : Fin n) (a : C.param) := F (C.atP a).toLinearMap ∘ L.v j
  have inside (j i) : L.v j i ∈ K :=
    sub (L.subset j (subset_convexHull ℝ _ (mem_range_self i)))
  have cg (j) : Continuous (g j) := continuous_pi fun i => C.image_point (inside j i)
  refine ⟨⋃ j, range (g j),⟨isCompact_iUnion (fun j => isCompact_range (cg j)),?_⟩,?_⟩
  · intro t ht
    obtain ⟨j,a,rfl⟩ := mem_iUnion.mp ht
    exact Projection.image_affineIndependent (C.atP a)
      (fun _ ⟨i,eq⟩ => eq ▸ C.pos a (inside j i)) (L.rank j)
  · rintro z e p ⟨a,h⟩ j
    refine mem_iUnion.mpr ⟨j,a,?_⟩
    funext i
    simp only [g,Function.comp_apply,h]
    exact (z.proj _ _ (p (inside j i))).symm

abbrev WithRows (z : Zoom) (T : Set FourNodes) (B : LocalScheme.Patch) :=
  ∀ j, z.apply ∘ B.C.v j ∈ T

theorem row_bounds (A : ChartFamily Turns.roof) (B : ChartFamily (Tet TetPassage.v)) :
    ∃ T, Tets T ∧
    (∀ z (e : H ≃ₗ[ℝ] H) h, A.Contains z e.toLinearMap → WithRows z T (turn e h)) ∧
    (∀ z (e : H ≃ₗ[ℝ] H) h, B.Contains z e.toLinearMap → WithRows z T (tunnelA e h)) ∧
    (∀ z (e : H ≃ₗ[ℝ] H) h, B.Contains z e.toLinearMap → WithRows z T (tunnelB e h)) := by
  have cl : IsClosed (Tet TetPassage.v) := (finite_range _).isCompact_convexHull.isClosed
  obtain ⟨T,t,p⟩ := A.covered TileCert.PA.filling
    (closure_minimal (diff_subset.trans interior_subset) Turns.roof_compact.isClosed)
  obtain ⟨U,u,q⟩ := B.covered TileCert.TA.filling
    (closure_minimal (diff_subset.trans interior_subset) cl)
  obtain ⟨V,v,r⟩ := B.covered TileCert.TB.filling
    (closure_minimal (diff_subset.trans interior_subset) cl)
  exact ⟨_,t.union (u.union v),fun z e h m j => Or.inl (p z e h m j),
    fun z e h m j => Or.inr (Or.inl (q z e h m j)),
    fun z e h m j => Or.inr (Or.inr (r z e h m j))⟩

end PolyHex.Prescribed.Unnumbered.SJ.ChartFamily
