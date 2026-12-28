import MovingFrames
import ShapeBounds
namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical
open Projection (H F D Hom PositiveOn)
open Frame (Realizes tetraMap tetrahedron)
open RealWeights (lift)

/-- A compact parameter space with a continuous family of homogeneous maps,
each injective and positive on the entire source. -/
structure ChartFamily (K : Set X) where
  param : Type
  [topo : TopologicalSpace param]
  [compact : CompactSpace param]
  atP : param → H ≃ₗ[ℝ] H
  pos : ∀ a, PositiveOn (atP a).toLinearMap K
  cont : ∀ x, Continuous (fun a => atP a x)

attribute [instance] ChartFamily.topo ChartFamily.compact

namespace ChartFamily
variable {K : Set X} (C : ChartFamily K)

def Contains (z : Zoom) (M : Hom) := ∃ a, (C.atP a).toLinearMap = z.homogeneous.comp M

theorem image_point {p : X} (h : p ∈ K) :
    Continuous (fun a => F (C.atP a).toLinearMap p) :=
  Parametric.projected (M:=fun a => (C.atP a).toLinearMap) (v:=fun _ => p)
    (C.cont (lift p)) (fun a => C.pos a h)

variable {T : Set FourNodes} {W : Set ℝ}

theorem compact_frames {n : ℕ} (v : Fin n → X) (select : Fin 4 → Fin n)
    (hi : AffineIndependent ℝ (v ∘ select)) (ht : Tets T) (hw : Scalars W) :
    ∃ C : ChartFamily (convexHull ℝ (range v)), ∀ (z : Zoom) (M : Hom) (q : Fin n → X)
      (w : Fin n → ℝ), Realizes M v q w → z.apply ∘ q ∘ select ∈ T →
      (∀ i, w i ∈ W) → C.Contains z M := by
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp ht.1
  letI : CompactSpace ↥W := isCompact_iff_compactSpace.mp hw.1
  let A := ↥T × (Fin 4 → ↥W)
  let e (a : A) := tetraMap (v ∘ select) a.1.val hi (ht.2 _ a.1.property)
    (fun i => (a.2 i).val) (fun i => hw.2 _ (a.2 i).property)
  have h (a : A) := (tetrahedron (v ∘ select) a.1.val hi (ht.2 _ a.1.property)
    (fun i => (a.2 i).val) (fun i => hw.2 _ (a.2 i).property)).homogeneous
  have ce (x : H) : Continuous (fun a => e a x) := by
    apply Parametric.linear (M:=fun a => (e a).toLinearMap)
      (Frame.homogeneousBasis _ hi) _ (continuous_const (y:=x))
    intro i
    simp only [Frame.homogeneousBasis_apply]
    have eq (a : A) : (e a).toLinearMap (lift ((v ∘ select) i)) =
        (a.2 i).val • lift (a.1.val i) := h a i
    simp only [eq]
    exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).smul
      (Parametric.lifted ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
  let P : Set A := ⋂ i, {a | D (e a).toLinearMap (v i) ∈ W}
  have cl : IsClosed P := isClosed_iInter fun i =>
    hw.1.isClosed.preimage ((continuous_apply 3).comp (ce (lift (v i))))
  letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp cl.isCompact
  have pos (a : P) : PositiveOn (e a.val).toLinearMap (convexHull ℝ (range v)) := by
    apply Projection.positive_convexHull
    rintro _ ⟨i,rfl⟩
    exact hw.2 _ (mem_iInter.mp a.property i)
  let C : ChartFamily (convexHull ℝ (range v)) := {
    param := ↥P
    atP := fun a => e a.val
    pos := pos
    cont := fun x => (ce x).comp continuous_subtype_val }
  refine ⟨C,fun z M q w m t g => ?_⟩
  let a : A := (⟨_,t⟩,fun i => ⟨w (select i),g _⟩)
  have eq : (e a).toLinearMap = z.homogeneous.comp M :=
    z.charts (q:=q ∘ select) (w:=w ∘ select) hi (fun i => m.homogeneous _) (h a)
  have mem : a ∈ P := by
    apply mem_iInter.mpr
    intro i
    change D (e a).toLinearMap (v i) ∈ W
    rw [eq]
    change z.homogeneous (M (lift (v i))) 3 ∈ W
    rw [z.last]
    change D M (v i) ∈ W
    rw [m.denominators]
    exact g i
  exact ⟨⟨a,mem⟩,eq⟩

end ChartFamily
end PolyHex.Prescribed.Unnumbered.SJ
