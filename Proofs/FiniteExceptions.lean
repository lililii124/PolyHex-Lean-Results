import VisibilitySeparator

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}

theorem regular {S : Set X} (v : IsOpen S) : closure (interior (closure S)) = closure S :=
  Subset.antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (interior_maximal subset_closure v))

theorem from_anchor (d : Domain K) (exceptions : {z ∈ K | ¬ LocalKernel K z}.Finite)
    (a : X) (m : a ∈ interior K) (fin : (blocked K a).Finite) :
    K ⊆ reach K a := by
  let S := reach (interior K) a
  let T := interior K ∩ (closure S)ᶜ
  have o : IsOpen S := reach_open isOpen_interior a
  have j : IsOpen T := isOpen_interior.inter isClosed_closure.isOpen_compl
  have s : S ⊆ interior K := fun _ h => h (right_mem_segment _ _ _)
  have t : T ⊆ interior K := inter_subset_left
  have cov : K = closure S ∪ closure T := by
    have f : interior K ⊆ closure S ∪ closure T := by
      intro x xk
      by_cases h : x ∈ closure S
      · exact Or.inl h
      exact Or.inr (subset_closure ⟨xk,h⟩)
    exact Subset.antisymm (d.solid.symm.subset.trans
      (closure_minimal f (isClosed_closure.union isClosed_closure)))
      (union_subset ((closure_mono s).trans d.solid.subset)
        ((closure_mono t).trans d.solid.subset))
  have f : (closure S ∩ closure T).Finite := by
    refine exceptions.subset (fun x h => ⟨cov.symm.subset (Or.inl h.1),?_⟩)
    exact no_crossing o j s t cov (shadow d fin m) h
  have sa : a ∈ S := by
    change segment ℝ a a ⊆ interior K
    rw [segment_same]
    exact singleton_subset_iff.mpr m
  have empty := (finite_separator d isClosed_closure isClosed_closure (regular o)
    (regular j) cov f).resolve_left (show (closure S).Nonempty from ⟨a,subset_closure sa⟩).ne_empty
  have eq : K = closure S := by rwa [empty,union_empty] at cov
  exact eq.subset.trans (closure_minimal (fun _ h => Subset.trans h interior_subset)
    (reach_closed d.compact.isClosed a))

theorem all_visible (d : Domain K) (fin : (bad K).Finite) (a : X) (m : a ∈ interior K) :
    K ⊆ reach K a := by
  refine from_anchor d (fin.subset ?_) a m (fin.subset (blocked_sub _))
  exact fun _ h => ⟨h.1,fun e => h.2 (local_kernel d h.1 e)⟩

/-- In dimension three the lines through the exceptional points cannot
separate a small open ball. The manifold charts rule out a finite separator. -/
theorem convex_of_finite (d : Domain K) (fin : (bad K).Finite) : Convex ℝ K := by
  intro x hx y hy a b h k e
  have sub : interior K ⊆ reach K y := by
    intro z hz
    change segment ℝ y z ⊆ K
    rw [segment_symm]
    exact all_visible d fin z hz hy
  have all := closure_minimal sub (reach_closed d.compact.isClosed y)
  have inside : segment ℝ y x ⊆ K := all (d.solid.symm.subset hx)
  rw [segment_symm] at inside
  exact inside ⟨a,b,h,k,e,rfl⟩

end PolyHex.Prescribed.Unnumbered.Unbent
