import ZonoGeneral

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (Z : SumData n) {B : Finset Tuple}

def blend (v : Fin n → X) : Params n →ₗ[ℝ] X where
  toFun t := ∑ i, t i • v i
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,Finset.smul_sum]

theorem blend_surjective (v : Fin n → X)
    (h : ∀ M : Form, (∀ i, M (v i) = 0) → M = 0) :
    Function.Surjective (blend v) := by
  rw [← LinearMap.range_eq_top]
  by_contra bad
  obtain ⟨L,nz,sub⟩ := Submodule.exists_le_ker_of_lt_top _
    (lt_top_iff_ne_top.mpr bad)
  apply nz
  apply h
  intro i
  have k : blend v (Pi.single i 1) = v i := by
    change (∑ j, (Pi.single i 1 : Params n) j • v j) = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ a
      simp [Pi.single_eq_of_ne a]
    · simp
  exact sub ⟨_,k⟩

theorem three (d : Domain Z.solid) : 3 ≤ n := by
  have s : Function.Surjective (blend Z.edge) := by
    apply blend_surjective
    intro P h
    by_contra nz
    apply not_flat d nz
    have eq (x) (hx : x ∈ Z.solid) : P x = P Z.origin := by
      obtain ⟨t,_,rfl⟩ := hx
      simp [point,map_sum,h]
    exact Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,fun y hy =>
      (eq y hy).trans (eq x hx).symm |>.le⟩)
  have m := (blend Z.edge).finrank_range_le
  rw [LinearMap.range_eq_top.mpr s] at m
  simpa only [Params,X,finrank_top,Module.finrank_pi,Fintype.card_fin] using m

def from_reduced (r : Z.reduced) (a : Admissible Z.solid B) : Data n where
  origin := Z.origin
  edge := Z.edge
  first := ⟨Fin.castLE (Z.three a.1),fun i j h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  axes f := LinearEquiv.ofBijective (blend (Z.edge ∘ f)) (by
    have h : Function.Surjective (blend (Z.edge ∘ f)) :=
      blend_surjective _ (fun _ e => Z.general r a f e)
    exact ⟨LinearMap.injective_iff_surjective.mpr h,h⟩)
  basis _ _ := rfl

theorem ready (r : Z.reduced) (a : Admissible Z.solid B) :
    ∃ D : Data n, D.solid = Z.solid := ⟨Z.from_reduced r a,rfl⟩

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
