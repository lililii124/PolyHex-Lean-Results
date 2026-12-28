import TetReference
import MovingFrames

namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical
namespace Parametric
open Reflection MirrorTet
open Projection (H Hom D F)
noncomputable section
abbrev TetNodes := Fin 4 → X

def original {s : Fin 3 → ℝ} (hs : ∀ i, 0 < s i) :=
  (template hs).fill.reindex (numbering total)

def vertex {s : Fin 3 → ℝ} (hs : ∀ i, 0 < s i) (i : Fin 86) (u : Corner) :=
  ((original hs).block i).cell.corner u

variable {p : TetNodes} (hp : AffineIndependent ℝ p)
  {s : Fin 3 → ℝ} (hs : ∀ i, 0 < s i)
  {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)

theorem vertex_inside (i u) : vertex hs i u ∈ flat '' solid P :=
  (original hs).subset i (((original hs).block i).cell.extreme u).1

theorem realized (i u) :
    ((realize hs p hp w hw).block i).cell.corner u =
      F (chart p hp w hw).toLinearMap (vertex hs i u) :=
  (original hs).map_vertex _ (chart_positive p hp w hw) (chart_image p hp w hw) i u

theorem zoomed (z : Zoom) (hz : AffineIndependent ℝ (z.apply ∘ p)) (i : Fin 86) :
    z.nodes ((realize hs p hp w hw).block i).cell.corner =
      ((realize hs (z.apply ∘ p) hz w hw).block i).cell.corner := by
  have eq := z.charts indep (chart_realizes p hp w hw).homogeneous
    (chart_realizes _ hz w hw).homogeneous
  funext u
  rw [Zoom.nodes,Function.comp_apply,realized,realized,eq,
    z.proj _ _ (chart_positive p hp w hw (vertex_inside hs i u))]

theorem transported {A : Type} [TopologicalSpace A] {t : A → TetNodes}
    {a : A → Fin 3 → ℝ} {b : A → Fin 4 → ℝ}
    (ht : ∀ x, AffineIndependent ℝ (t x)) (ha : ∀ x i, 0 < a x i)
    (hb : ∀ x i, 0 < b x i)
    (ct : ∀ i, Continuous (fun x => t x i)) (ca : ∀ i, Continuous (fun x => a x i))
    (cb : ∀ i, Continuous (fun x => b x i)) (i : Fin 86) (u : Corner) :
    Continuous (fun x => ((realize (ha x) (t x) (ht x) (b x) (hb x)).block i).cell.corner u) := by
  simp only [realized]
  have v : Continuous (fun x => vertex (ha x) i u) :=
    reference_node ca ha (numbering total i) u
  exact projected (M:=fun x => (chart (t x) (ht x) (b x) (hb x)).toLinearMap)
    (v:=fun x => vertex (ha x) i u)
    (coefficients (y:=t) (w:=b) indep
      (fun x => (chart_realizes _ (ht x) _ (hb x)).homogeneous) ct cb v)
    (fun x => chart_positive _ (ht x) _ (hb x) (vertex_inside _ _ _))

end
end Parametric
end PolyHex.Prescribed.Unnumbered.SJ
