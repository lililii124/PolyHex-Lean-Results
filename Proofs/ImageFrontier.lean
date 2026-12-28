import ReversePiece
import RelativeBall

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

namespace LocalImage
variable {S T A W U : Set X} {f g : X → X} {x y a : X}

theorem inverse_cont (d : Domain S) (cf : ContinuousOn f S)
    (inj : InjOn f S) : ContinuousOn (Function.invFunOn f S) (f '' S) := by
  let g := Function.invFunOn f S
  have lf : LeftInvOn g f S := inj.leftInvOn_invFunOn
  have rt : RightInvOn g f (f '' S) := fun _ m => Function.invFunOn_eq m
  have back : MapsTo g (f '' S) S := fun _ m => Function.invFunOn_mem m
  have cg : ContinuousOn g (f '' S) := by
    apply continuousOn_iff_isClosed.mpr
    intro T cl
    have c := (d.compact.inter_right cl).image_of_continuousOn (cf.mono inter_subset_left)
    refine ⟨_,c.isClosed,?_⟩
    ext y
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨g y,⟨back b,a⟩,rt b⟩,b⟩
    rintro ⟨⟨x,⟨a,b⟩,rfl⟩,k⟩
    exact ⟨(show g (f x) ∈ T by rwa [lf a]),k⟩
  exact cg

theorem from_injection (d : Domain S) (p : FiniteAffine S f) (cf : ContinuousOn f S)
    (inj : InjOn f S) : PLIso S (f '' S) := by
  have lf := inj.leftInvOn_invFunOn
  exact ⟨f,_,cf,inverse_cont d cf inj,fun _ h => mem_image_of_mem _ h,
    fun _ m => Function.invFunOn_mem m,⟨lf,fun _ m => Function.invFunOn_eq m⟩,p,reverse_pieces d p lf⟩

theorem boundary (cs : IsClosed S) (ct : IsClosed T)
    (cf : ContinuousOn f S) (cg : ContinuousOn g T)
    (ff : MapsTo f S T) (gg : MapsTo g T S) (inv : InvOn g f S T)
    (a : FiniteAffine S f) (b : FiniteAffine T g) :
    f '' frontier S = frontier T := by
  have l := into_interior ct a cf cg ff gg inv
  have r := into_interior cs b cg cf gg ff inv.symm
  apply Subset.antisymm
  · rintro _ ⟨x,m,rfl⟩
    have h := cs.frontier_subset m
    refine ⟨subset_closure (ff h),fun i => m.2 ?_⟩
    have u := r i
    rwa [inv.1 h] at u
  intro y m
  have h := ct.frontier_subset m
  refine ⟨g y,⟨subset_closure (gg h),fun i => m.2 ?_⟩,inv.2 h⟩
  have u := l i
  rwa [inv.2 h] at u

theorem injection_frontier (d : Domain S) (p : FiniteAffine S f) (cf : ContinuousOn f S)
    (inj : InjOn f S) : f '' frontier S = frontier (f '' S) := by
  let g := Function.invFunOn f S
  have lf : LeftInvOn g f S := inj.leftInvOn_invFunOn
  have rt : RightInvOn g f (f '' S) := fun _ m => Function.invFunOn_eq m
  have back : MapsTo g (f '' S) S := fun _ m => Function.invFunOn_mem m
  have cg : ContinuousOn g (f '' S) := inverse_cont d cf inj
  exact boundary d.compact.isClosed (d.compact.image_of_continuousOn cf).isClosed cf cg
    (fun _ h => mem_image_of_mem _ h) back ⟨lf,rt⟩ p (reverse_pieces d p lf)

end LocalImage

end PolyHex.Prescribed.Unnumbered.PL
