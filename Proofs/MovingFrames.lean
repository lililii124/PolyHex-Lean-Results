import ShapeControl
import Frame

namespace PolyHex.Prescribed.Unnumbered.SJ
open Cubical
open Projection (H Hom D F)
open RealWeights (lift lift_last lift_coord)
open Frame (homogeneousBasis homogeneousBasis_apply)
namespace Parametric
variable {A : Type} [TopologicalSpace A]

theorem lifted {v : A → X} (h : Continuous v) : Continuous (fun a => lift (v a)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [show Fin.last 3 = (3 : Fin 4) from rfl,lift_last]
    exact continuous_const
  · simp only [lift_coord]
    exact (continuous_apply j).comp h

theorem linear (B : Basis (Fin 4) ℝ H) {M : A → Hom} {x : A → H}
    (h : ∀ i, Continuous (fun a => M a (B i))) (cx : Continuous x) :
    Continuous (fun a => M a (x a)) := by
  have e (a) : M a (x a) = ∑ i, (B.coord i (x a)) • M a (B i) := by
    simpa only [Basis.coord_apply,map_sum,map_smul] using
      congrArg (M a) (B.sum_repr (x a)).symm
  simp_rw [e]
  exact continuous_finset_sum _ fun i _ =>
    ((B.coord i).continuous_of_finiteDimensional.comp cx).smul (h i)

theorem coefficients {p : Fin 4 → X} (hp : AffineIndependent ℝ p)
    {M : A → Hom} {y : A → Fin 4 → X} {w : A → Fin 4 → ℝ}
    (hw : ∀ a i, M a (lift (p i)) = w a i • lift (y a i))
    (cy : ∀ i, Continuous (fun a => y a i)) (cw : ∀ i, Continuous (fun a => w a i))
    {v : A → X} (cv : Continuous v) :
    Continuous (fun a => M a (lift (v a))) := by
  apply linear (homogeneousBasis p hp) _ (lifted cv)
  intro i
  simp only [homogeneousBasis_apply,hw]
  exact (cw i).smul (lifted (cy i))

theorem projected {M : A → Hom} {v : A → X}
    (h : Continuous (fun a => M a (lift (v a)))) (pos : ∀ a, 0 < D (M a) (v a)) :
    Continuous (fun a => F (M a) (v a)) := by
  apply continuous_pi
  intro j
  exact ((continuous_apply j.castSucc).comp h).div
    ((continuous_apply 3).comp h) (fun a => (pos a).ne')

end Parametric

namespace Zoom
noncomputable section

def homogeneous (z : Zoom) : Hom where
  toFun v := Fin.snoc (α:=fun _ : Fin 4 => ℝ)
    (fun j : Fin 3 => z.factor * (v j.castSucc - z.origin j * v 3)) (v 3)
  map_add' u v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply,Fin.snoc_last]
    · simp only [Pi.add_apply,Fin.snoc_castSucc]
      ring
  map_smul' t v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.smul_apply,Fin.snoc_last,RingHom.id_apply]
    · simp only [Pi.smul_apply,Fin.snoc_castSucc,RingHom.id_apply,smul_eq_mul]
      ring

theorem last (z : Zoom) (x : H) : z.homogeneous x 3 = x 3 :=
  Fin.snoc_last (α:=fun _ : Fin 4 => ℝ) (x 3)
    (fun k : Fin 3 => z.factor * (x k.castSucc - z.origin k * x 3))

theorem coord (z : Zoom) (x : H) (j : Fin 3) :
    z.homogeneous x j.castSucc = z.factor * (x j.castSucc - z.origin j * x 3) :=
  Fin.snoc_castSucc (α:=fun _ : Fin 4 => ℝ) (x 3)
    (fun k : Fin 3 => z.factor * (x k.castSucc - z.origin k * x 3)) j

theorem hom_lift (z : Zoom) (x : X) : z.homogeneous (lift x) = lift (z.apply x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show Fin.last 3 = (3 : Fin 4) from rfl,last,lift_last,lift_last]
  · rw [coord,lift_coord,lift_coord,lift_last,mul_one]
    rfl

theorem charts (z : Zoom) {p q : Fin 4 → X} {M N : Hom} {w : Fin 4 → ℝ}
    (hp : AffineIndependent ℝ p) (f : ∀ i, M (lift (p i)) = w i • lift (q i))
    (g : ∀ i, N (lift (p i)) = w i • lift (z.apply (q i))) :
    N = z.homogeneous.comp M := by
  apply (homogeneousBasis p hp).ext
  intro i
  rw [homogeneousBasis_apply,LinearMap.comp_apply,g,f,map_smul,hom_lift]

theorem proj (z : Zoom) (M : Hom) (x : X) (p : 0 < D M x) :
    z.apply (F M x) = F (z.homogeneous.comp M) x := by
  funext j
  change z.factor * ((M (lift x) j.castSucc / M (lift x) 3) - z.origin j) =
    z.homogeneous (M (lift x)) j.castSucc / z.homogeneous (M (lift x)) 3
  rw [coord,last]
  have nz : M (lift x) 3 ≠ 0 := p.ne'
  rw [eq_div_iff nz]
  field_simp
  ring_nf
  simp
end
end Zoom
end PolyHex.Prescribed.Unnumbered.SJ
