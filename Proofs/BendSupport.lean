import BendPieces

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

set_option maxHeartbeats 3000000
open Warp (w)

def pt (u : RingVertex) : Z :=
  ![src u 0,src u 1,src u 2 + |src u 0 - 1|]

theorem at_v (u : RingVertex) (i) : v u i = (pt u i : ℝ) := by
  change fold (half (src u)) i = _
  fin_cases i <;> simp [fold,half,pt] <;> ring

def coeff : Fin 4 → Z := ![![1,0,0],![0,1,0],![1,0,1],![-1,0,1]]
def form (i : Fin 4) : X →ₗ[ℝ] ℝ :=
  { toFun := fun x => (coeff i 0 : ℝ)*x 0+(coeff i 1 : ℝ)*x 1+(coeff i 2 : ℝ)*x 2
    map_add' := fun x y => by simp only [Pi.add_apply]; ring
    map_smul' := fun c x => by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
def score (i : Fin 4) (u : RingVertex) : ℤ :=
  coeff i 0 * pt u 0 + coeff i 1 * pt u 1 + coeff i 2 * pt u 2

theorem calc_form (i f j) : form i (quad f j) = (score i (w f j) : ℝ) := by
  simp [form,score,quad,at_v]

theorem nonzero (i) : form i ≠ 0 := by
  intro h
  have eq : form i ![1,1,3] = 0 := by rw [h,LinearMap.zero_apply]
  fin_cases i <;> norm_num [form,coeff] at eq

theorem planes : ∀ f, ∃ i, ∀ j, score i (w f j) = score i (w f 0) := by decide

theorem lines : ∀ f j, ∃ i, score i (w f (j+1)) = score i (w f j) ∧
    ((∀ k, k ≠ j → k ≠ j+1 → score i (w f j) < score i (w f k)) ∨
     (∀ k, k ≠ j → k ≠ j+1 → score i (w f k) < score i (w f j))) := by decide

theorem strict (f) : StrictPlanar (quad f) := by
  obtain ⟨i,p⟩ := planes f
  refine ⟨⟨form i,nonzero i,fun j => ?_⟩,fun j => ?_⟩
  · rw [calc_form,calc_form,p j]
  obtain ⟨i,a,b⟩ := lines f j
  rcases b with b|b
  · refine ⟨form i,form i (quad f j),rfl,?_,fun k u v => ?_⟩
    · rw [calc_form,calc_form,a]
    rw [calc_form,calc_form]
    exact Int.cast_lt.mpr (b k u v)
  refine ⟨-form i,-form i (quad f j),?_,?_,fun k u v => ?_⟩
  · rfl
  · rw [LinearMap.neg_apply,calc_form,calc_form,a]
  rw [LinearMap.neg_apply,neg_lt_neg_iff,calc_form,calc_form]
  exact Int.cast_lt.mpr (b k u v)

end
end PolyHex.Prescribed.Unnumbered.Bend
