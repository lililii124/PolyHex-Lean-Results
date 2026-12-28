import Atlas

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Radial
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def unit (v : E) : E := ‖v‖⁻¹ • v

theorem unit_mem {v : E} (hv : v ≠ 0) : unit v ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,unit,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem unit_cont {A : Type} [TopologicalSpace A] {f : A → E} (h : Continuous f)
    (nz : ∀ a, f a ≠ 0) : Continuous (fun a => unit (f a)) :=
  (h.norm.inv₀ fun a => norm_ne_zero_iff.mpr (nz a)).smul h

omit [NormedSpace ℝ E] in
theorem unit_norm (x : ↥(Metric.sphere (0 : E) 1)) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

theorem scale_unit (x : ↥(Metric.sphere (0 : E) 1)) {t : ℝ} (ht : 0 < t) :
    unit (t • x.val) = x.val := by
  rw [unit,norm_smul,unit_norm,Real.norm_of_nonneg ht.le,mul_one,inv_smul_smul₀ ht.ne']

theorem frontier_compact (d : Domain K) : IsCompact (frontier K) :=
  d.compact.of_isClosed_subset isClosed_frontier d.compact.isClosed.frontier_subset

/-- Normalize the ray from a visibility center. Compactness gives inverse continuity. -/
theorem kernel_sphere (d : Domain K) (ker : HasKernel K) :
    Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : X) 1)) := by
  obtain ⟨_,_,⟨z,h⟩,sub,vis⟩ := ker
  have hz := sub h
  have hv := vis z h
  have nz (x : ↥(frontier K)) : x.val - z ≠ 0 := by
    intro e
    exact x.property.2 ((sub_eq_zero.mp e).symm ▸ Cone.center_interior hz hv)
  let f : ↥(frontier K) → ↥(Metric.sphere (0 : X) 1) :=
    fun x => ⟨unit (x.val-z),unit_mem (nz x)⟩
  have cont : Continuous f :=
    (unit_cont (continuous_subtype_val.sub continuous_const) nz).subtype_mk _
  have atRay (x : ↥(frontier K)) :
      Cone.ray z (f x).val ‖x.val-z‖ = x.val := by
    change z + ‖x.val-z‖ • (‖x.val-z‖⁻¹ • (x.val-z)) = x.val
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz x)),add_sub_cancel]
  have one : Function.Injective f := by
    intro x y e
    have a := atRay x
    rw [e] at a
    have tx : Cone.ray z (f y).val ‖x.val-z‖ ∈ frontier K := a.symm ▸ x.property
    have ty : Cone.ray z (f y).val ‖y.val-z‖ ∈ frontier K := (atRay y).symm ▸ y.property
    have eq : ‖x.val-z‖ = ‖y.val-z‖ :=
      le_antisymm (Cone.frontier_last hv (norm_nonneg _) ty (d.compact.isClosed.frontier_subset tx))
        (Cone.frontier_last hv (norm_nonneg _) tx (d.compact.isClosed.frontier_subset ty))
    rw [eq,atRay] at a
    exact Subtype.ext a.symm
  have onto : Function.Surjective f := by
    intro u
    have ne : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; exact one_ne_zero)
    obtain ⟨t,ht,m⟩ := Cone.ray_hits d.compact.isClosed d.compact.isBounded hz hv ne
    refine ⟨⟨_,m⟩,Subtype.ext ?_⟩
    change unit (z + t • u.val - z) = u.val
    rw [add_sub_cancel_left,scale_unit u ht]
  letI : CompactSpace (↥(frontier K)) := isCompact_iff_compactSpace.mp (frontier_compact d)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨one,onto⟩) cont⟩

/-- Contract the complement of the removed point to its antipode. -/
theorem avoid (p u : ↥(Metric.sphere (0 : E) 1)) (ne : u ≠ p)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • u.val - (1-t) • p.val ≠ 0 := by
  intro h
  have eq := sub_eq_zero.mp h
  have he := congrArg norm eq
  rw [norm_smul,norm_smul,unit_norm,unit_norm,Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2),mul_one,mul_one] at he
  have pos : 0 < t := by linarith
  rw [← he] at eq
  apply ne
  apply Subtype.ext
  exact smul_right_injective E pos.ne' eq

theorem puncture (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1))
    (z : ↥(frontier K)) :
    ∃ H : X → ℝ → X, ∃ a : X,
      (∀ x ∈ frontier K, x ≠ z.val → H x 0 = a ∧ H x 1 = x) ∧
      ∀ b : X → X, ∀ t : X → ℝ, Continuous b → Continuous t →
        (∀ p ∈ Singular.Δ, b p ∈ frontier K ∧ b p ≠ z.val ∧ t p ∈ Icc 0 1) →
        ContinuousOn (fun p => H (b p) (t p)) Singular.Δ ∧
          ∀ p ∈ Singular.Δ, H (b p) (t p) ∈ frontier K := by
  classical
  let P := e z
  let left : X → E := Function.extend (Subtype.val : ↥(frontier K) → X)
    (fun x => (e x).val) (fun _ => 0)
  let right : E → X := Function.extend (Subtype.val : ↥(Metric.sphere (0 : E) 1) → E)
    (fun y => (e.symm y).val) (fun _ => 0)
  have L (x : ↥(frontier K)) : left x.val = (e x).val :=
    Subtype.val_injective.extend_apply _ _ _
  have R (y : ↥(Metric.sphere (0 : E) 1)) : right y.val = (e.symm y).val :=
    Subtype.val_injective.extend_apply _ _ _
  let H := fun x : X => fun t : ℝ => right (unit (t • left x - (1-t) • P.val))
  refine ⟨H,right (unit (-P.val)),?_,?_⟩
  · intro x hx _
    let y : ↥(frontier K) := ⟨x,hx⟩
    have ll : left x = (e y).val := L y
    simp only [H,zero_smul,sub_zero,one_smul,zero_sub,sub_self,ll,unit,unit_norm,
      inv_one,R,e.symm_apply_apply]
    exact ⟨trivial,trivial⟩
  · intro b t cb ct h
    let v : ↥Singular.Δ → ↥(frontier K) := fun p => ⟨b p.val,(h p.val p.property).1⟩
    have cv : Continuous v := (cb.comp continuous_subtype_val).subtype_mk _
    let g := fun p : ↥Singular.Δ => t p.val • (e (v p)).val - (1-t p.val) • P.val
    have cg : Continuous g :=
      ((ct.comp continuous_subtype_val).smul
        (continuous_subtype_val.comp (e.continuous.comp cv))).sub
        ((continuous_const.sub (ct.comp continuous_subtype_val)).smul continuous_const)
    have nz (p : ↥Singular.Δ) : g p ≠ 0 :=
      avoid P (e (v p)) (fun eq => (h _ p.property).2.1 (congrArg Subtype.val
        (e.injective eq))) (h _ p.property).2.2
    let k : ↥Singular.Δ → ↥(Metric.sphere (0 : E) 1) := fun p => ⟨unit (g p),unit_mem (nz p)⟩
    have ck : Continuous k := (unit_cont cg nz).subtype_mk _
    have eq (p : ↥Singular.Δ) : H (b p.val) (t p.val) = (e.symm (k p)).val := by
      have ll : left (b p.val) = (e (v p)).val := L (v p)
      unfold H
      rw [ll]
      exact R (k p)
    refine ⟨continuousOn_iff_continuous_restrict.mpr ?_,fun p hp => ?_⟩
    · exact (continuous_subtype_val.comp (e.symm.continuous.comp ck)).congr
        (fun p => (eq p).symm)
    · rw [show H (b p) (t p) = _ from eq ⟨p,hp⟩]
      exact (e.symm (k ⟨p,hp⟩)).property
end
end Radial
end PolyHex.Prescribed.Unnumbered
