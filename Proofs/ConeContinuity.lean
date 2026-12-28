import BallDomain

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

theorem radial_cont (s : RadialSkin S z) (cp : IsCompact S) (k : Along S z w f F)
    (cf : ContinuousOn f S) : ContinuousOn F (cone z S) := by
  let A := S ×ˢ Icc (0:ℝ) 1
  let a := fun p : X × ℝ => ray z (p.1-z) p.2
  let b := fun p : X × ℝ => ray w (f p.1-w) p.2
  have ca : Continuous a :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have cb : ContinuousOn b A := continuousOn_const.add (continuous_snd.continuousOn.smul
    ((cf.comp continuous_fst.continuousOn (fun _ h => h.1)).sub continuousOn_const))
  have eq : a '' A = cone z S := by
    ext x
    constructor
    · rintro ⟨⟨y,r⟩,⟨m,h⟩,rfl⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨y,m,?_⟩)
      rw [segment_eq_image']
      exact ⟨r,h,rfl⟩
    intro h
    rcases mem_insert_iff.mp h with e|q
    · obtain ⟨y,m⟩ := s.base
      exact ⟨(y,0),⟨m,left_mem_Icc.mpr zero_le_one⟩,by simp [a,Cone.ray,e]⟩
    obtain ⟨y,m,r⟩ := mem_iUnion₂.mp q
    rw [segment_eq_image'] at r
    obtain ⟨t,pos,g⟩ := r
    exact ⟨(y,t),⟨m,pos⟩,g⟩
  have compat (p) (h : p ∈ A) : F (a p) = b p := k p.1 h.1 p.2 h.2.1
  apply continuousOn_iff_isClosed.mpr
  intro D d
  obtain ⟨E,e,v⟩ := continuousOn_iff_isClosed.mp cb D d
  have c : IsCompact (b ⁻¹' D ∩ A) := by
    rw [v]
    exact (cp.prod isCompact_Icc).of_isClosed_subset (e.inter
      (cp.prod (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))).isClosed) inter_subset_right
  refine ⟨_,(c.image ca).isClosed,?_⟩
  rw [inter_eq_self_of_subset_left ((image_mono inter_subset_right).trans eq.subset),← eq]
  ext x
  constructor
  · rintro ⟨h,p,hp,rfl⟩
    exact ⟨p,⟨show b p ∈ D from (compat p hp) ▸ (show F (a p) ∈ D from h),hp⟩,rfl⟩
  rintro ⟨p,⟨u,h⟩,rfl⟩
  exact ⟨show F (a p) ∈ D from (compat p h).symm ▸ (show b p ∈ D from u),p,h,rfl⟩

theorem as_map (e : ↥S ≃ₜ ↥T) :
    ∃ h : X → X, ContinuousOn h S ∧ MapsTo h S T ∧ ∀ x : ↥S, h x = e x := by
  classical
  let h := fun x : X => if a : x ∈ S then (e ⟨x,a⟩).val else 0
  have eq (x : ↥S) : h x = (e x).val := dif_pos x.property
  refine ⟨h,?_,fun x a => (eq ⟨x,a⟩).symm ▸ (e ⟨x,a⟩).property,eq⟩
  rw [continuousOn_iff_continuous_restrict]
  have r : S.restrict h = fun x => (e x).val := funext eq
  rw [r]
  exact continuous_subtype_val.comp e.continuous

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
