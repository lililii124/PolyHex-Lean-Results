import SpherePunctures
import DualCuts
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
variable {K : Set X} {F q : ℕ} (Q : Grid K F q)

def offVertices : Set X := {x | x ∈ frontier K ∧ ∀ i k, (Q.quad i).v k ≠ x}

theorem preconnected (φ : ↥(frontier K) ≃ₜ Shell) :
    IsPreconnected (offVertices Q) := by
  let v (p : Fin F × Fin 4) : ↥(frontier K) :=
    ⟨(Q.quad p.1).v p.2,(Q.skin _).mpr ⟨p.1,((Q.quad p.1).corners p.2).1⟩⟩
  let Z := range fun p => (φ (v p)).val
  let f : Shell → X := fun u => (φ.symm u).val
  have same : f '' {x : Shell | x.val ∉ Z} = offVertices Q := by
    ext z
    constructor
    · rintro ⟨u,k,rfl⟩
      refine ⟨(φ.symm u).property,?_⟩
      intro i j h
      have eq : v (i,j) = φ.symm u := Subtype.ext h
      exact k ⟨(i,j),congrArg Subtype.val ((congrArg φ eq).trans (φ.apply_symm_apply u))⟩
    · intro k
      let x : ↥(frontier K) := ⟨z,k.1⟩
      refine ⟨φ x,?_,congrArg Subtype.val (φ.symm_apply_apply x)⟩
      rintro ⟨⟨i,j⟩,a⟩
      exact k.2 i j (congrArg Subtype.val (φ.injective (Subtype.ext a)))
  rw [← same]
  exact (punctured (finite_range _)).image f
    (continuous_subtype_val.comp φ.symm.continuous).continuousOn

theorem center (i : Fin F) : (offVertices Q ∩ (Q.quad i).body).Nonempty := by
  obtain ⟨z,u,v⟩ := (Q.quad i).diagonals
  have c := fun k => ((Q.quad i).corners k).1
  have hz := (Q.quad i).convex.openSegment_subset (c 0) (c 2) u
  refine ⟨z,⟨(Q.skin z).mpr ⟨i,hz⟩,?_⟩,hz⟩
  intro j k hit
  have p : z ∈ (Q.quad i).body.extremePoints ℝ := by
    rw [← hit] at hz ⊢
    exact Q.corner_transfer j k hz
  have b := (mem_extremePoints_iff_forall_segment.mp p).2
  have d := b _ (c 0) _ (c 2) (openSegment_subset_segment ℝ _ _ u)
  have e := b _ (c 1) _ (c 3) (openSegment_subset_segment ℝ _ _ v)
  rcases d with a|a <;> rcases e with t|t <;>
    have eq := (Q.quad i).inj (a.trans t.symm) <;> revert eq <;> decide

theorem cut_nonempty (φ : ↥(frontier K) ≃ₜ Shell)
    (A : Finset (Fin F)) (ne : A.Nonempty) (proper : A ≠ Finset.univ) :
    (cut Q A).Nonempty := by
  let U (p : Fin F → Prop) := ⋃ i : {i // p i}, (Q.quad i.val).body
  have closed (p) : IsClosed (U p) :=
    isClosed_iUnion_of_finite fun i => (finite_range (Q.quad i.val).v).isCompact_convexHull.isClosed
  have hit (p : Fin F → Prop) (i) (hi : p i) : (offVertices Q ∩ U p).Nonempty := by
    obtain ⟨x,hx,u⟩ := center Q i
    exact ⟨x,hx,mem_iUnion.mpr ⟨⟨i,hi⟩,u⟩⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj⟩ : ∃ j, j ∉ A := by
    by_contra! h
    exact proper (Finset.eq_univ_of_forall h)
  have cover : offVertices Q ⊆ U (· ∈ A) ∪ U (· ∉ A) := by
    intro x hx
    obtain ⟨f,u⟩ := (Q.skin x).mp hx.1
    by_cases fA : f ∈ A
    · exact Or.inl (mem_iUnion.mpr ⟨⟨f,fA⟩,u⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨f,fA⟩,u⟩)
  obtain ⟨z,hz,a,b⟩ := isPreconnected_closed_iff.mp (preconnected Q φ)
    _ _ (closed _) (closed _) cover (hit _ i hi) (hit _ j hj)
  obtain ⟨f,hf⟩ := mem_iUnion.mp a
  obtain ⟨g,hg⟩ := mem_iUnion.mp b
  have d : f.val ≠ g.val := fun eq => g.property (eq ▸ f.property)
  obtain ⟨s,t,e,_⟩ := Q.pair_edge d hf hg hz.2
  exact ⟨_,(cut_iff Q A _).mpr ⟨_,f.property,_,g.property,
    (mem_rim _ _ _).mpr ⟨s,rfl⟩,(mem_rim _ _ _).mpr ⟨t,e.symm⟩⟩⟩

end PolyHex.Prescribed.Unnumbered.Pairing
