import SelectPatch

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

namespace LocalImage
variable {S T A W U : Set X} {f g : X → X} {x y a : X}

theorem open_region (cf : ContinuousOn f S) (o : IsOpen W)
    (ix : x ∈ interior S) (h : f x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ MapsTo f V W := by
  obtain ⟨D,d,e⟩ := open_preimage cf o
  exact ⟨D ∩ interior S,d.inter isOpen_interior,⟨(e _ (interior_subset ix)).mpr h,ix⟩,
    inter_subset_right.trans interior_subset,fun z hz => (e _ (interior_subset hz.2)).mp hz.1⟩

theorem affine_interior (inj : InjOn f A) {l : X →ᵃ[ℝ] X} (h : EqOn f l A)
    (ix : x ∈ interior A) : f x ∈ interior (f '' A) := by
  have ji : InjOn l (interior A) := by
    intro u a v b e
    exact inj (interior_subset a) (interior_subset b)
      ((h (interior_subset a)).trans (e.trans (h (interior_subset b)).symm))
  have op := open_affine isOpen_interior ⟨x,ix⟩ ji
  have sub : l '' interior A ⊆ f '' A := by
    rintro _ ⟨u,a,rfl⟩
    exact ⟨_,interior_subset a,h (interior_subset a)⟩
  rw [h (interior_subset ix)]
  exact interior_maximal sub op (mem_image_of_mem _ ix)

theorem into_interior (cl : IsClosed T) (p : FiniteAffine S f) (cf : ContinuousOn f S)
    (cg : ContinuousOn g T) (ff : MapsTo f S T) (_gg : MapsTo g T S) (inv : InvOn g f S T) :
    MapsTo f (interior S) (interior T) := by
  intro x ix
  by_contra no
  have sx := interior_subset ix
  obtain ⟨W,o,w⟩ := open_preimage cg isOpen_interior (T:=interior S)
  have e : (W ∩ frontier T).Nonempty :=
    ⟨_,(w _ (ff sx)).mpr (by rw [inv.1 sx]; exact ix),subset_closure (ff sx),no⟩
  obtain ⟨U,u,⟨y,m,bd⟩,s,chooseA⟩ := active p cf o e
  have yt := cl.frontier_subset bd
  have here : g y ∈ interior S := (w y yt).mp (s m)
  have uy : f (g y) ∈ U := by rwa [inv.2 yt]
  obtain ⟨V,v,a,b,t⟩ := open_region cf u here uy
  obtain ⟨A,sub,cp,cv,⟨z,iz⟩,⟨l,agree⟩,edge⟩ := chooseA V v ⟨_,a⟩ b t
  have ja : InjOn f A := inv.1.injOn.mono sub
  have full : (interior (f '' A)).Nonempty := ⟨_,affine_interior ja agree iz⟩
  have cv' : Convex ℝ (f '' A) := by
    rw [agree.image_eq]
    exact cv.affine_image l
  have sub' : f '' A ⊆ T := image_subset_iff.mpr fun _ h => ff (sub h)
  obtain ⟨D,d,my,near⟩ := squeeze cl u m bd (cp.image_of_continuousOn (cf.mono sub)).isClosed
    cv' full sub' (fun r i j => edge ⟨i,j⟩)
  obtain ⟨R,r,j,k,aD⟩ := open_region cf d here (by rwa [inv.2 yt])
  have inside : R ⊆ A := by
    intro a ma
    obtain ⟨b,hb,eq⟩ := near ⟨aD ma,ff (k ma)⟩
    exact inv.1.injOn (sub hb) (k ma) eq ▸ hb
  have hit := interior_mono sub' (affine_interior ja agree (interior_maximal inside r j))
  rw [inv.2 yt] at hit
  exact bd.2 hit

end LocalImage

end PolyHex.Prescribed.Unnumbered.PL
