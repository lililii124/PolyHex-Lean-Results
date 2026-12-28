import OutsidePatch

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

namespace LocalImage
variable {S T A W U : Set X} {f g : X → X} {x y a : X}

/-- Shrink the open set while retaining a frontier point. At the end
every listed closed set still meeting the open set contains its entire
frontier trace. No dimension or generic-position condition is needed. -/
theorem shrink (J : Finset (Set X)) (c : ∀ A ∈ J, IsClosed A)
    (o : IsOpen W) (m : (W ∩ frontier T).Nonempty) :
    ∃ U : Set X, IsOpen U ∧ (U ∩ frontier T).Nonempty ∧ U ⊆ W ∧
      ∀ A ∈ J, (U ∩ A).Nonempty → U ∩ frontier T ⊆ A := by
  classical
  induction J using Finset.induction_on generalizing W with
  | empty => exact ⟨W,o,m,Subset.rfl,by simp⟩
  | @insert A J _ ih =>
    have c' : ∀ D ∈ J, IsClosed D := fun D h => c D (Finset.mem_insert_of_mem h)
    by_cases s : W ∩ frontier T ⊆ A
    · obtain ⟨U,u,n,i,z⟩ := ih c' o m
      refine ⟨U,u,n,i,?_⟩
      intro D h e
      rcases Finset.mem_insert.mp h with rfl|d
      · exact (inter_subset_inter i (Subset.refl _)).trans s
      exact z D d e
    obtain ⟨x,⟨hx,f⟩,n⟩ := Set.not_subset.mp s
    have q : IsOpen (W ∩ Aᶜ) := o.inter (c A (Finset.mem_insert_self _ _)).isOpen_compl
    obtain ⟨U,u,k,i,z⟩ := ih c' q ⟨x,⟨hx,n⟩,f⟩
    refine ⟨U,u,k,i.trans inter_subset_left,?_⟩
    intro D h e
    rcases Finset.mem_insert.mp h with rfl|d
    · obtain ⟨p,a,b⟩ := e
      exact ((i a).2 b).elim
    exact z D d e

theorem active (p : FiniteAffine S f) (cf : ContinuousOn f S) (o : IsOpen W)
    (m : (W ∩ frontier T).Nonempty) :
    ∃ U : Set X, IsOpen U ∧ (U ∩ frontier T).Nonempty ∧ U ⊆ W ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ S → MapsTo f V U →
      ∃ A : Set X, A ⊆ S ∧ IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
        (∃ l : X →ᵃ[ℝ] X, EqOn f l A) ∧ U ∩ frontier T ⊆ f '' A := by
  classical
  obtain ⟨I,fin,cov,cert⟩ := p
  have sub (A) (a : A ∈ I) : A ⊆ S := fun x hx => (cov x).mpr ⟨A,a,hx⟩
  have cp (A) (a : A ∈ I) : IsCompact A := by
    obtain ⟨_,u,e⟩ := (cert _ a).1
    exact e.symm ▸ u.isCompact_convexHull
  let J := fin.toFinset.image (fun A => f '' A)
  have closed (D) (h : D ∈ J) : IsClosed D := by
    obtain ⟨A,m,rfl⟩ := Finset.mem_image.mp h
    have a := fin.mem_toFinset.mp m
    exact ((cp _ a).image_of_continuousOn (cf.mono (sub _ a))).isClosed
  obtain ⟨U,u,n,k,keep⟩ := shrink J closed o m
  refine ⟨U,u,n,k,?_⟩
  intro V v pos vs fu
  have part := open_part fin (fun A a => (cp A a).isClosed)
    (fun x h => (cov x).mp h) v pos vs
  obtain ⟨A,a,x,xv,xi⟩ := part
  obtain ⟨⟨E,_,e⟩,b⟩ := cert _ a
  refine ⟨A,sub A a,cp A a,e.symm ▸ convex_convexHull ℝ E,⟨x,xi⟩,b,?_⟩
  exact keep _ (Finset.mem_image.mpr ⟨A,fin.mem_toFinset.mpr a,rfl⟩)
    ⟨f x,fu xv,x,interior_subset xi,rfl⟩

end LocalImage

end PolyHex.Prescribed.Unnumbered.PL
