import FiniteCut
import FiniteExceptions

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical
variable {K : Set X}

/-- Closed solids satisfying the finite separator property stay connected
when a finite set of arbitrary points, including boundary points, is removed. -/
theorem puncturable_iff (cp : IsCompact K) (c : IsConnected K)
    (reg : closure (interior K) = K) :
    Puncturable K ↔ ∀ A B : Set X, IsClosed A → IsClosed B →
      closure (interior A) = A → closure (interior B) = B →
      K = A ∪ B → (A ∩ B).Finite → A = ∅ ∨ B = ∅ := by
  refine ⟨fun d _ _ => d.separator,?_⟩
  intro cut
  refine ⟨cp,c,reg,?_⟩
  intro T t
  let U := interior K ∩ Tᶜ
  have op : IsOpen U := isOpen_interior.inter t.isClosed.isOpen_compl
  have sub : U ⊆ K \ T := fun _ m => ⟨interior_subset m.1,m.2⟩
  have cl : closure U = K := by
    refine Subset.antisymm (closure_minimal (sub.trans diff_subset) cp.isClosed) ?_
    have h : interior K ⊆ closure U := fun x hx =>
      isOpen_interior.inter_closure ⟨hx,(Winding.small t).dense x⟩
    exact reg.symm.subset.trans (closure_minimal h isClosed_closure)
  apply isPreconnected_closed_iff.mpr
  intro A B a b cover hitA hitB
  by_contra no
  let S := U ∩ Bᶜ
  let V := U ∩ Aᶜ
  have so : IsOpen S := op.inter b.isOpen_compl
  have vo : IsOpen V := op.inter a.isOpen_compl
  have sa : closure S ⊆ A := closure_minimal (fun _ m =>
    (cover (sub m.1)).resolve_right m.2) a
  have vb : closure V ⊆ B := closure_minimal (fun _ m =>
    (cover (sub m.1)).resolve_left m.2) b
  have eq : K = closure S ∪ closure V := by
    have glue : U = S ∪ V := by
      refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
      intro x m
      by_cases r : x ∈ B
      · exact Or.inr ⟨m,fun k => no ⟨x,sub m,k,r⟩⟩
      exact Or.inl ⟨m,r⟩
    exact cl.symm.trans ((congrArg closure glue).trans closure_union)
  have fin : (closure S ∩ closure V).Finite := by
    refine t.subset ?_
    intro x m
    by_contra n
    exact no ⟨x,⟨eq.symm.subset (Or.inl m.1),n⟩,sa m.1,vb m.2⟩
  have e := cut _ _ isClosed_closure isClosed_closure
    (Unbent.regular so) (Unbent.regular vo) eq fin
  obtain ⟨x,u,v⟩ := hitA
  obtain ⟨y,r,q⟩ := hitB
  rcases e with e|e
  · exact no ⟨x,u,v,vb ((eq.subset u.1).resolve_left
      (fun h => (show x ∈ (∅ : Set X) from e.subset h).elim))⟩
  exact no ⟨y,r,sa ((eq.subset r.1).resolve_right
    (fun h => (show y ∈ (∅ : Set X) from e.subset h).elim)),q⟩

theorem puncturable_of_domain (d : Domain K) : Puncturable K :=
  (puncturable_iff d.compact d.connected d.solid).mpr (fun _ _ => finite_separator d)

end PolyHex.Prescribed.Unnumbered.PL
