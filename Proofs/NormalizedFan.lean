import CommonApex
import ScaleQuality
import BaseFamily

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical BoundaryQuads SJ
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

theorem point_fan (d : Domain K) (Q : Grid K F q)
    {z : X} (hz : z ∈ K) (vis : Cone.Visible K z) (hq : RationalPoint z) :
    ∃ f : Fan Q, f.z = z := by
  let diag : Fin F → Bool := fun _ => false
  let e := triangleNumbering F
  let v := fun i => halfTriple (Q.quad (e i).1) (diag (e i).1) (e i).2
  have hull (i) : Tri (v i) = Q.triangle diag (e i) :=
    half_hull (Q.quad (e i).1) (diag (e i).1) (e i).2
  have diff : Function.Injective (fun i => Tri (v i)) := by
    intro i j h
    exact e.injective (Q.triangle_injective diag ((hull i).symm.trans (h.trans (hull j))))
  have meet (i j) : IsExtreme ℝ (Tri (v i)) (Tri (v i) ∩ Tri (v j)) := by
    rw [hull,hull]
    exact Q.triangle_contact diag _ _
  have skin (x) : x ∈ frontier K ↔ ∃ i, x ∈ Tri (v i) := by
    rw [Q.triangle_skin diag x]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨e.symm j,by rw [hull,e.apply_symm_apply]; exact hj⟩
    · rintro ⟨i,hi⟩
      rw [hull] at hi
      exact ⟨_,hi⟩
  have prescribed (S) : (∃ i, S = Tri (v i)) ↔
      ∃ f b, S = halfQuad (Q.quad f) (diag f) b := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(e i).1,(e i).2,hull i⟩
    · rintro ⟨f,b,rfl⟩
      refine ⟨e.symm (f,b),?_⟩
      rw [hull,e.apply_symm_apply]
      rfl
  obtain ⟨t,eq⟩ := cone_grid d Q diag v (fun _ => half_independent _ _ _)
    diff meet skin prescribed z hz vis
  refine ⟨⟨z,hz,vis,hq,t,fun f => ⟨fun _ _ => Cone.center_interior hz vis,
    fun _ _ => hq,?_,?_⟩⟩,rfl⟩
  · intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  · intro i _ b
    refine ⟨e.symm (i,b),?_⟩
    rw [eq,PyramidFaces.tet_eq]
    change peak z (Tri (v _)) = peak z (Q.triangle diag (i,b))
    rw [hull,e.apply_symm_apply]

def Normalized (η : ℝ) (Q : Grid K F q) (z : Zoom) : Prop :=
  ∀ i, (∀ j, ‖z.apply ((Q.quad i).v j)‖ ≤ 1) ∧ Volume.Separated η (z.apply ∘ (Q.quad i).v)

private theorem norm_len (v : X) : ‖v‖ ≤ len v := by
  have pos : 0 ≤ len v := Real.sqrt_nonneg _
  apply (pi_norm_le_iff_of_nonneg pos).mpr
  intro i
  rw [Real.norm_eq_abs]
  have eq : len v ^ 2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ pos
  rw [sq_abs,eq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

variable {η : ℝ} {B : Finset Tuple}

theorem normalized_fan (pos : 0 < η) (L : Lists Q B) (R : Regular η K B) :
    ∃ (f : Fan Q) (z : Zoom), z.origin = f.z ∧ Normalized (η/2) Q z := by
  obtain ⟨d,_,cv,_,D,dpos,dia,o,ho,detlb⟩ := R
  let A (f : ↥B) (j : Fin 4) (x : X) :=
    |det (f.val j - x) (f.val (j+1) - x) (f.val (j+2) - x)|
  let S := interior K ∩ ⋂ f, ⋂ j, {x | (η/2)*D^3 < A f j x}
  have op : IsOpen S := isOpen_interior.inter (isOpen_iInter_of_finite fun f =>
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      (Sign.cont_det (continuous_const.sub continuous_id)
        (continuous_const.sub continuous_id) (continuous_const.sub continuous_id)).abs)
  have inside : o ∈ S := by
    refine ⟨ho,mem_iInter.mpr (fun f => mem_iInter.mpr fun j => ?_)⟩
    exact (mul_lt_mul_of_pos_right (half_lt_self pos) (pow_pos dpos 3)).trans_le
      (detlb f.val f.property j)
  obtain ⟨a,ha,rat⟩ := PolyHex.Rational.open_choice op ⟨o,inside⟩
  have vis : Cone.Visible K a := by
    intro y hy t ht
    rcases ht.1.eq_or_lt with e|p
    · rw [← e,sub_zero,one_smul,zero_smul,add_zero]
      exact ha.1
    · exact cv.openSegment_interior_self_subset_interior ha.1 hy
        ⟨1-t,t,sub_pos.mpr ht.2,p,sub_add_cancel _ _,rfl⟩
  obtain ⟨f,fa⟩ := point_fan d Q (interior_subset ha.1) vis rat
  let z : Zoom := ⟨a,D⁻¹,inv_pos.mpr dpos⟩
  refine ⟨f,z,fa.symm,?_⟩
  intro i
  constructor
  · intro j
    have y : (Q.quad i).v j ∈ K := d.compact.isClosed.frontier_subset
      ((Q.skin _).mpr ⟨i,subset_convexHull ℝ _ (mem_range_self j)⟩)
    refine (norm_len _).trans ?_
    rw [Zoom.apply,Zoom.norm _ z.pos]
    exact (mul_le_mul_of_nonneg_left (dia.1 _ y a (interior_subset ha.1)) z.pos.le).trans_eq
      (inv_mul_cancel₀ dpos.ne')
  · intro j
    let b : ↥B := ⟨(Q.quad i).v,(L _).mpr ⟨i,rfl⟩⟩
    have m : η/2 * D^3 < A b j a := mem_iInter.mp (mem_iInter.mp ha.2 b) j
    simp only [Function.comp_apply,Zoom.apply,Zoom.volume,abs_mul,abs_of_pos (pow_pos z.pos 3)]
    change η/2 ≤ (D⁻¹)^3 * A b j a
    rw [inv_pow,inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos dpos 3)).mpr m.le

end PolyHex.Prescribed.Unnumbered.Pairing
