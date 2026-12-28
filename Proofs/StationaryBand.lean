import BandAllocation
import ShapeBounds

namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical MirrorBand Reflection
open Projection (F D)
noncomputable section

/-- In the prototype chart every lateral panel uses unit weights. -/
def prototype (M : Model) :=
  (M.filling (w:=fun _ => (1:ℝ)) (fun _ => one_pos)).choose

theorem prototype_base (M : Model) (b : Bool) : (prototype M).HasFacet (M.endBody b) :=
  (M.filling (w:=fun _ => (1:ℝ)) (fun _ => one_pos)).choose_spec.2.1 b

theorem prototype_side (M : Model) (b k) :
    WeightedTriangle.Carried (prototype M) (M.lateral b k) (fun _ => 1) := by
  have c := (M.filling (w:=fun _ => (1:ℝ)) (fun _ => one_pos)).choose_spec.2.2.1 b k
  have e : weights (fun _ => (1:ℝ)) k = fun _ => 1 := by funext i; fin_cases i <;> rfl
  rw [← e]
  exact c

namespace Station
variable (B : Band)

def source (i : Fin 332) := ((prototype B.Y.model).block i).cell.corner

def root (x : X) :=
  ∃ y ∈ flat '' solid B.Y.model.supports, F B.Y.e.toLinearMap y = x

open scoped Classical in
def weight (x : X) : RealWeights.Positive :=
  if h : root B x then ⟨D B.Y.e.toLinearMap h.choose,B.Y.epos h.choose_spec.1⟩
  else ⟨1,one_pos⟩

theorem weight_image (y : X) (hy : y ∈ flat '' solid B.Y.model.supports) :
    (weight B (F B.Y.e.toLinearMap y)).val = D B.Y.e.toLinearMap y := by
  classical
  have h : root B (F B.Y.e.toLinearMap y) := ⟨y,hy,rfl⟩
  have e : h.choose = y := Projection.injOn_of_homogeneous B.Y.e.injective B.Y.epos
    h.choose_spec.1 hy h.choose_spec.2
  simp only [weight,dif_pos h,e]

theorem side (b k j) :
    (1:ℝ) * D B.Y.e.toLinearMap (B.Y.model.lateral b k j) =
      1 * (weight B (B.Y.side b k.1 k.2 j)).val := by
  rw [← B.Y.map_lateral b k j,weight_image]
  rw [B.Y.model.lateral_loc]
  exact B.Y.model.loc_mem _ _

def fixed : HexFilling B.body (Fin 332) :=
  (prototype B.Y.model).map B.Y.e B.Y.epos (B.Y.onto.trans B.fit.body)

theorem fixed_corner (i u) :
    ((fixed B).block i).cell.corner u = F B.Y.e.toLinearMap (source B i u) :=
  (prototype B.Y.model).map_vertex B.Y.e B.Y.epos (B.Y.onto.trans B.fit.body) i u

theorem fixed_cap (b) : (fixed B).HasFacet (B.cap b) := by
  rw [B.cap_eq,← B.Y.map_cap]
  exact (prototype B.Y.model).map_facet B.Y.e B.Y.epos (B.Y.onto.trans B.fit.body)
    (prototype_base _ _)

theorem fixed_side (b i cut) :
    WeightedTriangle.Carried (fixed B) (B.side b i cut)
      (fun j => (weight B (B.side b i cut j)).val) := by
  obtain ⟨hu,ha,c⟩ := prototype_side B.Y.model b (i,cut)
  exact WeightedTriangle.carry_image hu ha (B.Y.denominator_pos b (i,cut))
    (B.Y.map_lateral b (i,cut)) (one_pos : (0:ℝ) < 1) (side B b (i,cut))
    _ (fun k => (prototype B.Y.model).map_facet B.Y.e B.Y.epos
      (B.Y.onto.trans B.fit.body) (c k))
    (B.Y.side_indep b i cut) (fun j => (weight B _).property)
end Station
end
end PolyHex.Prescribed.Unnumbered.SJ
