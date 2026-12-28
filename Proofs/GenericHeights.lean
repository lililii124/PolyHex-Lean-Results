import Zonotope

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

/-- Avoid finitely many forbidden homogeneous equations, perturbing
one coordinate vector at a time. -/
theorem avoid_costs {ι : Type} (F : ι → Params n →ₗ[ℝ] ℝ)
    (nz : ∀ i, ∃ v, F i v ≠ 0) (S : Finset ι) : ∃ w, ∀ i ∈ S, F i w ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨w,good⟩ := ih
    obtain ⟨v,t⟩ := nz i
    let f := fun j => -(F j w) / F j v
    obtain ⟨a,out⟩ := ((insert i S).image f).exists_not_mem
    refine ⟨w + a • v,?_⟩
    intro j h e
    rw [map_add,map_smul,smul_eq_mul] at e
    by_cases z : F j v = 0
    · rw [z,mul_zero,add_zero] at e
      rcases Finset.mem_insert.mp h with rfl|l
      · exact t z
      exact good _ l e
    apply out
    exact Finset.mem_image.mpr ⟨j,h,(div_eq_iff z).mpr (by linarith only [e])⟩

namespace Data
variable (D : Data n)

def residual (f : Triple n) (j : Fin n) : Params n →ₗ[ℝ] ℝ where
  toFun w := D.gain w (D.plane w f) j
  map_add' a b := by
    simp only [gain,plane,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a b := by
    simp only [gain,plane,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem choose_height : ∃ w, D.generic w := by
  classical
  let I := {a : Triple n × Fin n // a.2 ∉ range a.1}
  let F := fun a : I => D.residual a.val.1 a.val.2
  have nz (a : I) : ∃ v, F a v ≠ 0 := by
    let v : Params n := fun i => if a.val.2 = i then 1 else 0
    have e (i : Fin 3) : v (a.val.1 i) = 0 :=
      if_neg (fun h => a.property ⟨i,h.symm⟩)
    refine ⟨v,?_⟩
    change (∑ i, (D.axes a.val.1).symm (D.edge a.val.2) i * v (a.val.1 i)) - v a.val.2 ≠ 0
    have one : v a.val.2 = 1 := if_pos rfl
    simp [e,one]
  obtain ⟨w,t⟩ := avoid_costs F nz Finset.univ
  exact ⟨w,fun f j h => sub_ne_zero.mp (t ⟨(f,j),h⟩ (Finset.mem_univ _))⟩

theorem axis_edge (f : Triple n) (i : Fin 3) :
    D.axes f (Pi.single i 1) = D.edge (f i) := by
  rw [D.basis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ n
    simp [Pi.single_eq_of_ne n]
  · simp

theorem coord_edge (f : Triple n) (i : Fin 3) :
    (D.axes f).symm (D.edge (f i)) = Pi.single i 1 := by
  rw [← D.axis_edge f i,LinearEquiv.symm_apply_apply]

theorem exact_on (w : Params n) (f : Triple n) (i : Fin 3) :
    D.plane w f (D.edge (f i)) = w (f i) := by
  change (∑ k, (D.axes f).symm (D.edge (f i)) k * w (f k)) = _
  rw [D.coord_edge,Finset.sum_eq_single i]
  · simp
  · intro j _ n
    simp [Pi.single_eq_of_ne n]
  · simp

theorem unique_plane (f : Triple n) (w : Params n) (L : Form)
    (h : ∀ i, L (D.edge (f i)) = w (f i)) : L = D.plane w f := by
  apply LinearMap.ext
  intro x
  change L x = ∑ i, (D.axes f).symm x i * w (f i)
  nth_rw 1 [← (D.axes f).apply_symm_apply x]
  rw [D.basis,map_sum]
  simp only [map_smul,smul_eq_mul,h]

end Data
end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
