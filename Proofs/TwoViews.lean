import CornerRegions

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K D P N V W : Set X} {p : X}

theorem linked_to {z : X} (m : z ∈ P) (h : ∀ x ∈ P, openSegment ℝ x z ⊆ P) :
    IsPreconnected P := by
  have seg (x) (hx : x ∈ P) : segment ℝ x z ⊆ P := by
    intro u hu
    by_cases l : x = u
    · exact l ▸ hx
    by_cases r : z = u
    · exact r ▸ m
    exact h x hx (mem_openSegment_of_ne_left_right l r hu)
  apply isPreconnected_of_forall_pair
  intro x a y b
  exact ⟨_,union_subset (seg _ a) (seg _ b),Or.inl (left_mem_segment _ _ _),
    Or.inr (left_mem_segment _ _ _),IsPreconnected.union z
    (right_mem_segment _ _ _) (right_mem_segment _ _ _)
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected⟩

theorem side_closed (cl : IsClosed K) (pc : IsPreconnected P)
    (avoid : ∀ x ∈ P, x ∉ frontier K) (m : (P ∩ K).Nonempty) : closure P ⊆ K := by
  have cover : P ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases k : x ∈ K
    · exact Or.inl (by_contra fun n => avoid x hx ⟨subset_closure k,n⟩)
    exact Or.inr k
  obtain ⟨x,a,b⟩ := m
  have u : (P ∩ interior K).Nonempty := ⟨x,a,(cover a).resolve_right (fun r => r b)⟩
  exact closure_minimal ((pc.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
    (disjoint_left.mpr (fun _ i n => n (interior_subset i))) cover u).trans interior_subset) cl

/-- Each side has its own subset of viewpoints. Neither side itself
has to be convex. -/
theorem two_views (cl : IsClosed K) (reg : closure (interior K) = K)
    (fr : p ∈ frontier K) (o : IsOpen D) (m : p ∈ D)
    (vo : IsOpen V) (a : p ∈ closure V) (wo : IsOpen W) (b : p ∈ closure W)
    (pc : IsPreconnected P) (nc : IsPreconnected N)
    (pa : ∀ x ∈ P, x ∉ frontier K) (na : ∀ x ∈ N, x ∉ frontier K)
    (pos : ∀ y ∈ D, y ∉ N → ∀ z ∈ V, openSegment ℝ y z ⊆ P)
    (neg : ∀ y ∈ D, y ∉ P → ∀ z ∈ W, openSegment ℝ y z ⊆ N) :
    LocalKernel K p := by
  have step {x y} {S : Set X} (h : openSegment ℝ x y ⊆ S) :
      segment ℝ x y ⊆ closure S :=
    segment_subset_closure_openSegment.trans (closure_mono h)
  by_cases hit : (P ∩ K).Nonempty
  · have left := side_closed cl pc pa hit
    have no : ¬ (N ∩ K).Nonempty := by
      intro k
      obtain ⟨z,u⟩ := Nonempty.of_closure (show (closure V).Nonempty from ⟨p,a⟩)
      apply fr.2
      refine interior_maximal (t := D) ?_ o m
      intro x hx
      by_cases n : x ∈ N
      · exact side_closed cl nc na k (subset_closure n)
      exact left (step (pos x hx n z u) (left_mem_segment _ _ _))
    exact ⟨D,V,o,m,vo,a,fun y h z e =>
      (step (pos y h.1 (fun n => no ⟨y,n,h.2⟩) z e)).trans left⟩
  obtain ⟨x,r,i⟩ := mem_closure_iff.mp (reg.symm.subset (cl.frontier_subset fr)) D o m
  obtain ⟨z,u⟩ := Nonempty.of_closure (show (closure W).Nonempty from ⟨p,b⟩)
  have nt := step (neg x r (fun e => hit ⟨x,e,interior_subset i⟩) z u) (left_mem_segment _ _ _)
  obtain ⟨y,l,n⟩ := mem_closure_iff.mp nt (interior K) isOpen_interior i
  have right := side_closed cl nc na ⟨y,n,interior_subset l⟩
  exact ⟨D,W,o,m,wo,b,fun q h t e =>
    (step (neg q h.1 (fun k => hit ⟨q,k,h.2⟩) t e)).trans right⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
