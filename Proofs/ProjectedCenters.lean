import ReferenceCenters
import CompactFrames

namespace PolyHex.Prescribed.Unnumbered.SJ.Volume
open Set Cubical Frame
open Projection (H F D PositiveOn)
open RealWeights (lift)

theorem controlled_children (C : ChartFamily Turns.roof) {U : Set X} (h : Centers U) :
    ∃ T, Tets T ∧ ∀ (z : Zoom) (e : H ≃ₗ[ℝ] H), PositiveOn e.toLinearMap Turns.roof →
      C.Contains z e.toLinearMap → ∀ u ∈ U, ∀ i,
        z.apply ∘ (F e.toLinearMap ∘ children referencePyramid u i) ∈ T := by
  letI : CompactSpace ↥U := isCompact_iff_compactSpace.mp h.1
  let g (i : Fin 5) (t : C.param × ↥U) :=
    F (C.atP t.1).toLinearMap ∘ children referencePyramid t.2.val i
  have inside (u : ↥U) (i j) : children referencePyramid u.val i j ∈ Turns.roof :=
    (h.2.2.2 _ u.property i).2 (mem_range_self j)
  have cg (i) : Continuous (g i) := by
    apply continuous_pi
    intro j
    let v (t : C.param × ↥U) := children referencePyramid t.2.val i j
    have cv : Continuous v :=
      (continuous_apply j).comp ((child_cont i).comp (continuous_subtype_val.comp continuous_snd))
    apply Parametric.projected (v:=v) (M:=fun t : C.param × ↥U => (C.atP t.1).toLinearMap)
      _ (fun t => C.pos t.1 (inside t.2 i j))
    exact Parametric.linear (homogeneousBasis MirrorTet.vertices MirrorTet.indep)
      (M:=fun t : C.param × ↥U => (C.atP t.1).toLinearMap) (x:=fun t => lift (v t))
      (fun k => (C.cont _).comp (continuous_fst (Y:=↥U))) (Parametric.lifted cv)
  refine ⟨⋃ i, range (g i),⟨isCompact_iUnion (fun i => isCompact_range (cg i)),?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hv
    exact Projection.image_affineIndependent (C.atP t.1)
      (fun _ ⟨j,eq⟩ => eq ▸ C.pos t.1 (inside t.2 i j)) (h.2.2.2 _ t.2.property i).1
  · rintro z e p ⟨a,eq⟩ u hu i
    refine mem_iUnion.mpr ⟨i,(a,⟨u,hu⟩),?_⟩
    funext j
    simp only [g,Function.comp_apply,eq]
    exact (z.proj _ _ (p (inside ⟨u,hu⟩ i j))).symm

end PolyHex.Prescribed.Unnumbered.SJ.Volume
