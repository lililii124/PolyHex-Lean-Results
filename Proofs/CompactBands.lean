import StationaryBand
import CompactFrames

namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical MirrorBand Reflection
open Projection (H Hom F D PositiveOn)
open RealWeights (lift)
namespace ChartFamily
variable {K : Set X} (C : ChartFamily K)

def BoundedBand (S : Set Nodes) (W : Set ℝ) (z : Zoom) (Y : Frustum) :=
  (∀ i, z.nodes (F Y.e.toLinearMap ∘ ((prototype Y.model).block i).cell.corner) ∈ S) ∧
  ∀ x ∈ flat '' solid Y.model.supports, D Y.e.toLinearMap x ∈ W

theorem of_band {S : Set Nodes} {W : Set ℝ} {z : Zoom} {B : Band}
    (h : BoundedBand S W z B.Y) (o : (1:ℝ) ∈ W) :
    Within S z (Station.fixed B) ∧ ∀ x, (Station.weight B x).val ∈ W := by
  constructor
  · intro i
    have eq : ((Station.fixed B).block i).cell.corner =
        F B.Y.e.toLinearMap ∘ ((prototype B.Y.model).block i).cell.corner :=
      funext (Station.fixed_corner B i)
    rw [eq]
    exact h.1 i
  · intro x
    unfold Station.weight
    split
    · rename_i y
      exact h.2 _ y.choose_spec.1
    · exact o

theorem column {x y : Row} {μ : ℝ} (b : ColumnData x y μ)
    (sub : hull x y ⊆ K) :
    ∃ S W, Shapes S ∧ Scalars W ∧
      ∀ (z : Zoom) (e : H ≃ₗ[ℝ] H) (p : PositiveOn e.toLinearMap (hull x y)),
        C.Contains z e.toLinearMap → BoundedBand S W z (b.place e p) := by
  let R := flat '' solid b.model.supports
  let M (a) := b.e.trans (C.atP a)
  have pos (a) : PositiveOn (M a).toLinearMap R :=
    (b.place (C.atP a) (fun _ h => C.pos a (sub h))).epos
  have c (u : H) : Continuous (fun a => (M a).toLinearMap u) := C.cont (b.e u)
  let L (a) := (prototype b.model).map (M a) (pos a) rfl
  have h (i u) : Continuous (fun a => ((L a).block i).cell.corner u) := by
    simp only [L,HexFilling.map_vertex]
    let v := ((prototype b.model).block i).cell.corner u
    have inside : v ∈ R := (prototype b.model).subset i
      (((prototype b.model).block i).cell.extreme u).1
    exact Parametric.projected (M:=fun a => (M a).toLinearMap) (v:=fun _ => v)
      (c (lift v)) (fun a => pos a inside)
  obtain ⟨S,hs,f⟩ := gather (fun a i => ((L a).block i).cell) h
  letI : CompactSpace ↥R := isCompact_iff_compactSpace.mp (prototype b.model).compact
  let d (t : C.param × ↥R) := D (M t.1).toLinearMap t.2.val
  have cd : Continuous d := by
    have g : Continuous (fun t : C.param × ↥R =>
        (M t.1).toLinearMap (lift t.2.val)) :=
      Parametric.linear (Frame.homogeneousBasis MirrorTet.vertices MirrorTet.indep)
        (M:=fun t : C.param × ↥R => (M t.1).toLinearMap) (x:=fun t => lift t.2.val)
        (fun i => (c _).comp (continuous_fst (Y:=↥R)))
        (Parametric.lifted (continuous_subtype_val.comp continuous_snd))
    exact (continuous_apply 3).comp g
  have hd : Scalars (range d) := by
    refine ⟨isCompact_range cd,?_⟩
    rintro _ ⟨t,rfl⟩
    exact pos _ t.2.property
  refine ⟨S,range d,hs,hd,?_⟩
  rintro z e p ⟨a,eq⟩
  let Y := b.place e p
  have me : (M a).toLinearMap = z.homogeneous.comp Y.e.toLinearMap := by
    change (C.atP a).toLinearMap.comp b.e.toLinearMap = _
    rw [eq]
    rfl
  constructor
  · intro i
    have same : z.nodes (F Y.e.toLinearMap ∘ ((prototype b.model).block i).cell.corner) =
        ((L a).block i).cell.corner := by
      funext u
      have inside := (prototype b.model).subset i
        (((prototype b.model).block i).cell.extreme u).1
      simp only [L,HexFilling.map_vertex,Zoom.nodes,Function.comp_apply,me]
      exact z.proj _ _ (Y.epos inside)
    exact same.symm ▸ f a i
  · intro u hu
    refine ⟨(a,⟨u,hu⟩),?_⟩
    change D (M a).toLinearMap u = D Y.e.toLinearMap u
    rw [me]
    exact z.last _

end ChartFamily
end PolyHex.Prescribed.Unnumbered.SJ
