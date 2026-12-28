import Enclosed
import PuncturedSolid

namespace PolyHex.Prescribed.Unnumbered.PL.Puncturable
open Set Cubical

/-- This is the point where the manifold argument in Puncture can be
replaced by the deletion property of the new solid. -/
theorem separator
    {K A B : Set X} (d : Puncturable K) (ac : IsClosed A) (bc : IsClosed B)
    (ar : closure (interior A) = A) (br : closure (interior B) = B)
    (cover : K = A ∪ B) (fin : (A ∩ B).Finite) : A = ∅ ∨ B = ∅ := by
  by_contra! h
  have hit {S : Set X} (sub : S ⊆ K) (ne : S.Nonempty) (r : closure (interior S) = S) :
      ((K \ (A ∩ B)) ∩ S).Nonempty := by
    have m : (interior S).Nonempty := by
      by_contra bad
      rw [not_nonempty_iff_eq_empty.mp bad,closure_empty] at r
      exact ne.ne_empty r.symm
    obtain ⟨x,n,k⟩ := (Winding.small fin).dense.exists_mem_open isOpen_interior m
    exact ⟨x,⟨sub (interior_subset k),n⟩,interior_subset k⟩
  obtain ⟨x,k,a,b⟩ := isPreconnected_closed_iff.mp (d.remove_finite _ fin)
    A B ac bc (diff_subset.trans cover.subset)
    (hit (subset_union_left.trans cover.symm.subset) h.1 ar)
    (hit (subset_union_right.trans cover.symm.subset) h.2 br)
  exact k.2 ⟨a,b⟩

end PolyHex.Prescribed.Unnumbered.PL.Puncturable
