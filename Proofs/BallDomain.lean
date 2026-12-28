import OpenPiece

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

variable {S T : Set X} {f g : X → X}

theorem solid_map (d : Domain S) (p : FiniteAffine S f) (cf : ContinuousOn f S)
    (inj : InjOn f S) : closure (interior (f '' S)) = f '' S := by
  apply Subset.antisymm (closure_minimal interior_subset (d.compact.image_of_continuousOn cf).isClosed)
  rintro _ ⟨x,hx,rfl⟩
  apply mem_closure_iff.mpr
  intro W o m
  obtain ⟨U,u,e⟩ := open_preimage cf o
  have solid : x ∈ closure (interior S) := d.solid.symm.subset hx
  have ne : (U ∩ interior S).Nonempty := mem_closure_iff.mp solid U u ((e x hx).mpr m)
  obtain ⟨V,v,n,b,l,h⟩ := piece p (u.inter isOpen_interior) ne (inter_subset_right.trans interior_subset)
  have sub := (b.trans inter_subset_right).trans interior_subset
  have i : InjOn l V := by
    intro a ha k hk same
    exact inj (sub ha) (sub hk) ((h ha).trans (same.trans (h hk).symm))
  have inside : l '' V ⊆ f '' S := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,sub ha,h ha⟩
  obtain ⟨y,hy⟩ := n
  exact ⟨l y,(h hy) ▸ (e y (sub hy)).mp (b hy).1,
    interior_maximal inside (open_affine v ⟨y,hy⟩ i) (mem_image_of_mem _ hy)⟩

theorem lift_charts (h : Manifold S) (cf : ContinuousOn f S) (cg : ContinuousOn g T)
    (ff : MapsTo f S T) (gg : MapsTo g T S) (inv : InvOn g f S T) : Manifold T := by
  intro y hy
  obtain ⟨U,V,o,p,m,⟨a⟩⟩ := h (g y) (gg hy)
  obtain ⟨W,q,e⟩ := open_preimage cg o
  have front : MapsTo g (W ∩ T) (U ∩ S) :=
    fun x hx => ⟨(e x hx.2).mp hx.1,gg hx.2⟩
  have back : MapsTo f (U ∩ S) (W ∩ T) := by
    intro x hx
    exact ⟨(e _ (ff hx.2)).mpr (by rw [inv.1 hx.2]; exact hx.1),ff hx.2⟩
  let z : ↥(W ∩ T) ≃ₜ ↥(U ∩ S) := {
    toFun := fun x => ⟨g x,front x.property⟩
    invFun := fun x => ⟨f x,back x.property⟩
    left_inv := fun x => Subtype.ext (inv.2 x.property.2)
    right_inv := fun x => Subtype.ext (inv.1 x.property.2)
    continuous_toFun := (cg.mono inter_subset_right).restrict_mapsTo front
    continuous_invFun := (cf.mono inter_subset_right).restrict_mapsTo back }
  exact ⟨W,V,q,p,(e _ hy).mpr m,⟨z.trans a⟩⟩

theorem PLIso.domain (h : PLIso S T) (d : Domain S) : Domain T := by
  obtain ⟨f,g,cf,cg,ff,gg,inv,p,_⟩ := h
  have eq : f '' S = T := Subset.antisymm (image_subset_iff.mpr ff)
    (fun x r => ⟨g x,gg r,inv.2 r⟩)
  refine ⟨?_,?_,?_,lift_charts d.manifold cf cg ff gg inv⟩
  · rw [← eq]
    exact d.compact.image_of_continuousOn cf
  · rw [← eq]
    exact d.connected.image f cf
  rw [← eq]
  exact solid_map d p cf inv.1.injOn

theorem Ball.domain (h : Ball K) : Domain K := PLIso.domain h CubeExample.domain

end PolyHex.Prescribed.Unnumbered.PL
