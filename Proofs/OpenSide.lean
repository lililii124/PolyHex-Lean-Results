import PuncturedSolid
import VisibilitySeparator

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

open Winding

/-- On a proper regular closed set, pieces of a disconnection of the
interior would cut the boundary even away from the finite exceptions. -/
theorem connected_side (cl : IsClosed K) (reg : closure (interior K) = K)
    (proper : K ≠ univ) (e : ↥(frontier K) ≃ₜ Pairing.Shell)
    (t : {x ∈ K | ¬ LocalKernel K x}.Finite) : IsPreconnected (interior K) := by
  apply isPreconnected_closed_iff.mpr
  intro A B ca cb sub left right
  by_contra no
  let T := {x ∈ K | ¬ LocalKernel K x}
  let P := closure (interior K ∩ A)
  let R := closure (interior K ∩ B)
  have cov : K ⊆ P ∪ R := by
    have q : interior K ⊆ P ∪ R := by
      intro x m
      exact (sub m).imp (fun h => subset_closure ⟨m,h⟩) (fun h => subset_closure ⟨m,h⟩)
    exact reg.symm.subset.trans (closure_minimal q (isClosed_closure.union isClosed_closure))
  have meet {D E : Set X} (d : IsClosed D) (ne : (interior K ∩ D).Nonempty)
      (a : IsClosed E) (cv : interior K ⊆ D ∪ E) (n : ∀ x ∈ interior K, x ∈ D → x ∈ E → False) :
      ((frontier K \ T) ∩ closure (interior K ∩ D)).Nonempty := by
    obtain ⟨x,h,j⟩ := ne
    have op : IsOpen (interior K ∩ Eᶜ) := isOpen_interior.inter a.isOpen_compl
    obtain ⟨u,k,m,b⟩ := (small t).dense.exists_mem_open op ⟨x,h,n x h j⟩
    obtain ⟨v,av,vk⟩ := ((small t).avoid k).exists_mem_open cl.isOpen_compl
      (nonempty_compl.mpr proper)
    let C := closure (interior K ∩ D)
    have cover : segment ℝ u v ⊆ C ∪ ((interior K)ᶜ ∪ E) := by
      intro w _
      by_cases i : w ∈ interior K
      · exact (cv i).imp (fun l => subset_closure ⟨i,l⟩) Or.inr
      exact .inr (.inl i)
    obtain ⟨w,q,g,r⟩ := isPreconnected_closed_iff.mp (convex_segment u v).isPreconnected _ _
      isClosed_closure (isOpen_interior.isClosed_compl.union a) cover
      ⟨u,left_mem_segment ℝ _ _,subset_closure ⟨m,(cv m).resolve_right b⟩⟩
      ⟨v,right_mem_segment ℝ _ _,.inl (fun h => vk (interior_subset h))⟩
    have wk := closure_mono (show interior K ∩ D ⊆ K from
      inter_subset_left.trans interior_subset) g
    have wd := closure_minimal inter_subset_right d g
    exact ⟨w,⟨⟨wk,fun i => n w i wd (r.resolve_left (not_not.mpr i))⟩,
      Set.disjoint_left.mp av q⟩,g⟩
  have ap := meet ca left cb sub (fun _ i l r => no ⟨_,i,l,r⟩)
  have ar := meet cb right ca (sub.trans (union_comm _ _).subset) (fun _ i r l => no ⟨_,i,l,r⟩)
  obtain ⟨x,⟨hx,good⟩,a,b⟩ := isPreconnected_closed_iff.mp (shell_minus e t) P R
    isClosed_closure isClosed_closure (fun _ h => cov (cl.frontier_subset h.1)) ap ar
  have k : LocalKernel K x := by_contra fun h => good ⟨cl.frontier_subset hx,h⟩
  obtain ⟨U,W,o,m,u,p,view⟩ := k
  obtain ⟨z,_,r⟩ := mem_closure_iff.mp p _ o m
  obtain ⟨y,j,i,l⟩ := mem_closure_iff.mp a _ o m
  obtain ⟨v,h,g,w⟩ := mem_closure_iff.mp b _ o m
  have leg {q} (a : q ∈ U ∩ interior K) : segment ℝ q z ⊆ interior K :=
    Unbent.interior_join (o.inter isOpen_interior) u
      (fun x n => view x ⟨n.1,interior_subset n.2⟩) a r
  have pc : IsPreconnected (segment ℝ y z ∪ segment ℝ v z) :=
    IsPreconnected.union z (right_mem_segment _ _ _) (right_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
  have ss := union_subset (leg ⟨j,i⟩) (leg ⟨h,g⟩)
  obtain ⟨q,c,f⟩ := isPreconnected_closed_iff.mp pc A B ca cb (ss.trans sub)
    ⟨y,.inl (left_mem_segment _ _ _),l⟩ ⟨v,.inr (left_mem_segment _ _ _),w⟩
  exact no ⟨q,ss c,f⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
