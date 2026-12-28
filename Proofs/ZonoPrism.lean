import ZonoParameters

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section

/-- An invertible affine map transports the face poset. -/
def pull {A B : Set X} {f : X → X} (a : Convex ℝ A) (m : MapsTo f A B)
    (l : ∀ x y z, z ∈ openSegment ℝ x y → f z ∈ openSegment ℝ (f x) (f y))
    (S : FacePoset B) : FacePoset A :=
  ⟨A ∩ f ⁻¹' S.val,by
    refine ⟨convex_iff_openSegment_subset.mpr ?_,inter_subset_left,?_⟩
    · intro x hx y hy z h
      exact ⟨a.openSegment_subset hx.1 hy.1 h,
        S.property.1.openSegment_subset hx.2 hy.2 (l x y z h)⟩
    intro x hx y hy z hz h
    obtain ⟨p,q⟩ := S.property.2.2 (m hx) (m hy) hz.2 (l x y z h)
    exact ⟨⟨hx,p⟩,⟨hy,q⟩⟩⟩

theorem face_transport {A B : Set X} {f g : X → X} (a : Convex ℝ A) (b : Convex ℝ B)
    (m : MapsTo f A B) (n : MapsTo g B A) (u : Function.LeftInverse g f)
    (v : Function.RightInverse g f)
    (l : ∀ x y z, z ∈ openSegment ℝ x y → f z ∈ openSegment ℝ (f x) (f y))
    (r : ∀ x y z, z ∈ openSegment ℝ x y → g z ∈ openSegment ℝ (g x) (g y)) :
    Nonempty (FacePoset A ≃o FacePoset B) := by
  refine ⟨⟨⟨pull b n r,pull a m l,?_,?_⟩,?_⟩⟩
  · intro S
    apply Subtype.ext
    ext x
    change (x ∈ A ∧ f x ∈ B ∧ g (f x) ∈ S.val) ↔ x ∈ S.val
    rw [u x]
    exact ⟨fun h => h.2.2,fun h => ⟨S.property.2.1 h,m (S.property.2.1 h),h⟩⟩
  · intro S
    apply Subtype.ext
    ext x
    change (x ∈ B ∧ g x ∈ A ∧ f (g x) ∈ S.val) ↔ x ∈ S.val
    rw [v x]
    exact ⟨fun h => h.2.2,fun h => ⟨S.property.2.1 h,n (S.property.2.1 h),h⟩⟩
  · intro S T
    change B ∩ g ⁻¹' S.val ⊆ B ∩ g ⁻¹' T.val ↔ S.val ⊆ T.val
    constructor
    · intro h x k
      have e := h (show f x ∈ B ∩ g ⁻¹' S.val from
        ⟨m (S.property.2.1 k),show g (f x) ∈ S.val from (u x).symm ▸ k⟩)
      exact (u x) ▸ (show g (f x) ∈ T.val from e.2)
    exact fun h _ k => ⟨k.1,h k.2⟩

theorem prism (p : X) (T : X ≃ₗ[ℝ] X) :
    let A := (fun u => p + T u) '' CubeExample.cube
    IsCompact A ∧ Convex ℝ A ∧ Nonempty (FacePoset A ≃o FacePoset CubeExample.cube) := by
  let f := fun u => p + T u
  let g := fun x => T.symm (x-p)
  let A := f '' CubeExample.cube
  have u : Function.LeftInverse g f := fun x => by simp [g,f]
  have v : Function.RightInverse g f := by
    intro x
    dsimp only [g,f]
    rw [LinearEquiv.apply_symm_apply,add_comm,sub_add_cancel]
  have swap (x y : X) (a b : ℝ) (e : a+b = 1) :
      f (a • x + b • y) = a • f x + b • f y := by
    dsimp only [f]
    rw [map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm (a • p),
      ← add_smul,e,one_smul]
  have cv : Convex ℝ A := by
    rintro _ ⟨x,h,rfl⟩ _ ⟨y,k,rfl⟩ a b ha hb e
    exact ⟨_,CubeExample.cube_convex h k ha hb e,swap _ _ _ _ e⟩
  have into : MapsTo g A CubeExample.cube := by
    rintro _ ⟨x,h,rfl⟩
    rwa [u x]
  refine ⟨CubeExample.domain.compact.image (continuous_const.add T.toLinearMap.continuous_of_finiteDimensional),
    cv,face_transport cv CubeExample.cube_convex into (mapsTo_image f _) v u ?_ ?_⟩
  · rintro x y _ ⟨a,b,ha,hb,e,rfl⟩
    refine ⟨a,b,ha,hb,e,?_⟩
    apply u.injective
    rw [swap _ _ _ _ e,v x,v y,v _]
  rintro x y _ ⟨a,b,ha,hb,e,rfl⟩
  exact ⟨a,b,ha,hb,e,(swap _ _ _ _ e).symm⟩

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
