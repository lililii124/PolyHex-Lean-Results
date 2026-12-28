import InteriorPL

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

namespace LocalImage
variable {S T A W U : Set X} {f g : X → X} {x y a : X}

theorem inverse_affine {l : X →ᵃ[ℝ] X} (iv : LeftInvOn g f A) (e : EqOn f l A)
    (u : (interior A).Nonempty) :
    ∃ r : X →ᵃ[ℝ] X, EqOn g r (f '' A) := by
  have inj : InjOn l (interior A) := by
    intro x a y b h
    exact iv.injOn (interior_subset a) (interior_subset b)
      ((e (interior_subset a)).trans (h.trans (e (interior_subset b)).symm))
  have j := linear_injective isOpen_interior u inj
  let L := LinearEquiv.ofBijective l.linear ⟨j,LinearMap.injective_iff_surjective.mp j⟩
  let r : X →ᵃ[ℝ] X := {
    toFun := fun y => L.symm (y - l 0)
    linear := L.symm.toLinearMap
    map_vadd' := by
      intro y v
      change L.symm (v + y - l 0) = L.symm v + L.symm (y - l 0)
      rw [add_sub_assoc,map_add] }
  refine ⟨r,?_⟩
  rintro _ ⟨x,m,rfl⟩
  change g (f x) = L.symm (f x - l 0)
  have t : l (x+0) = l.linear x + l 0 := l.map_vadd 0 x
  rw [add_zero] at t
  rw [iv m,e m,t,add_sub_cancel_right]
  exact (L.symm_apply_apply x).symm

theorem reverse_pieces (d : Domain S) (p : FiniteAffine S f) (iv : LeftInvOn g f S) :
    FiniteAffine (f '' S) g := by
  classical
  obtain ⟨I,fin,cov,cert⟩ := p
  have sub (A) (a : A ∈ I) : A ⊆ S := fun x hx => (cov x).mpr ⟨A,a,hx⟩
  have cl (A) (a : A ∈ I) : IsClosed A := by
    obtain ⟨_,u,e⟩ := (cert _ a).1
    exact e.symm ▸ u.isCompact_convexHull.isClosed
  let J := {A ∈ I | (interior A).Nonempty}
  have fj : J.Finite := fin.subset (fun _ a => a.1)
  let R := ⋃ A ∈ J, A
  have closed : IsClosed R := fj.isClosed_biUnion (fun A a => cl A a.1)
  have all : S ⊆ R := by
    intro x hx
    by_contra out
    have ne : (Rᶜ ∩ interior S).Nonempty :=
      mem_closure_iff.mp (d.solid.symm.subset hx) Rᶜ closed.isOpen_compl out
    obtain ⟨A,a,y,⟨no,_⟩,i⟩ := open_part fin cl (fun x m => (cov x).mp m)
      (closed.isOpen_compl.inter isOpen_interior) ne (inter_subset_right.trans interior_subset)
    exact no (mem_iUnion₂.mpr ⟨A,⟨a,y,i⟩,interior_subset i⟩)
  refine ⟨(fun A => f '' A) '' J,fj.image _,fun y => ?_,?_⟩
  · constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨A,a,k⟩ := mem_iUnion₂.mp (all h)
      exact ⟨_,⟨A,a,rfl⟩,x,k,rfl⟩
    rintro ⟨_,⟨A,a,rfl⟩,x,k,rfl⟩
    exact ⟨x,sub A a.1 k,rfl⟩
  rintro _ ⟨A,a,rfl⟩
  obtain ⟨⟨E,t,e⟩,l,h⟩ := cert A a.1
  refine ⟨⟨l '' E,t.image _,?_⟩,inverse_affine (fun x m => iv (sub A a.1 m)) h a.2⟩
  change f '' A = convexHull ℝ (l '' E)
  rw [h.image_eq,e,l.image_convexHull]

end LocalImage

end PolyHex.Prescribed.Unnumbered.PL
