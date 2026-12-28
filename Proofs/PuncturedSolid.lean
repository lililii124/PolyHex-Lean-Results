import SpherePunctures
import ThinBarrier
import BareSurface

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

theorem small {T : Set X} (t : T.Finite) : Thin T := by
  refine ⟨(fun x => ({x} : Set X)) '' T,t.image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact collinear_singleton _ _
  exact fun x h => mem_sUnion.mpr ⟨{x},⟨x,h,rfl⟩,mem_singleton x⟩

/-- A separation after deleting a thin set would already separate
the remaining boundary. Each side meets the boundary along a segment
to an exterior point chosen to avoid that set. -/
theorem pass_to_solid (cp : IsCompact K) {T : Set X} (t : Thin T)
    (c : IsPreconnected (frontier K \ T)) : IsPreconnected (K \ T) := by
  apply isPreconnected_closed_iff.mpr
  intro A B a b sub meetA meetB
  by_contra no
  have reaches {D E : Set X} (d : IsClosed D) (e : IsClosed E) (cov : K \ T ⊆ D ∪ E)
      (apart : ∀ x ∈ K \ T, x ∈ D → x ∈ E → False)
      (ne : ((K \ T) ∩ D).Nonempty) : ((frontier K \ T) ∩ D).Nonempty := by
    obtain ⟨x,⟨h,n⟩,u⟩ := ne
    have out : Kᶜ.Nonempty := nonempty_compl.mpr cp.ne_univ
    obtain ⟨y,avoid,r⟩ := (t.avoid n).exists_mem_open cp.isClosed.isOpen_compl out
    have part : segment ℝ x y ⊆ (K ∩ D) ∪ ((interior K)ᶜ ∪ E) := by
      intro z m
      by_cases k : z ∈ K
      · rcases cov ⟨k,Set.disjoint_left.mp avoid m⟩ with v|v
        · exact .inl ⟨k,v⟩
        · exact .inr (.inr v)
      exact .inr (.inl (fun h => k (interior_subset h)))
    obtain ⟨z,m,⟨k,v⟩,w⟩ := isPreconnected_closed_iff.mp
      (convex_segment x y).isPreconnected _ _ (cp.isClosed.inter d)
      (isOpen_interior.isClosed_compl.union e) part
      ⟨x,left_mem_segment ℝ x y,h,u⟩
      ⟨y,right_mem_segment ℝ x y,.inl (fun k => r (interior_subset k))⟩
    have free := Set.disjoint_left.mp avoid m
    exact ⟨z,⟨⟨subset_closure k,w.resolve_right (apart z ⟨k,free⟩ v)⟩,free⟩,v⟩
  have left := reaches a b sub (fun x h m k => no ⟨x,h,m,k⟩) meetA
  have right := reaches b a (sub.trans (union_comm _ _).subset)
    (fun x h m k => no ⟨x,h,k,m⟩) meetB
  have inc : frontier K \ T ⊆ K \ T :=
    fun _ h => ⟨cp.isClosed.frontier_subset h.1,h.2⟩
  obtain ⟨x,m,k⟩ := isPreconnected_closed_iff.mp c _ _ a b (inc.trans sub) left right
  exact no ⟨x,inc m,k⟩

theorem shell_minus (e : ↥(frontier K) ≃ₜ Pairing.Shell) {T : Set X} (t : T.Finite) :
    IsPreconnected (frontier K \ T) := by
  let g := fun x : ↥(frontier K) => (e x).val
  let D := g '' {x : ↥(frontier K) | x.val ∈ T}
  have fin : D.Finite := (t.preimage (Subtype.val_injective.injOn)).image g
  let f := fun x : Pairing.Shell => (e.symm x).val
  have eq : f '' {x : Pairing.Shell | x.val ∉ D} = frontier K \ T := by
    ext x
    constructor
    · rintro ⟨y,r,rfl⟩
      exact ⟨(e.symm y).property,fun h => r ⟨e.symm y,h,congrArg Subtype.val (e.apply_symm_apply y)⟩⟩
    intro u
    let y : ↥(frontier K) := ⟨x,u.1⟩
    refine ⟨e y,?_,congrArg Subtype.val (e.symm_apply_apply y)⟩
    rintro ⟨z,k,h⟩
    have a : z = y := e.injective (Subtype.ext h)
    exact u.2 (a ▸ (show z.val ∈ T from k) : y.val ∈ T)
  rw [← eq]
  exact (Pairing.punctured fin).image f (continuous_subtype_val.comp e.symm.continuous).continuousOn

end PolyHex.Prescribed.Unnumbered.PL.Winding
