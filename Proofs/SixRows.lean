import SixNeighbors
import MeshClique
import PairedPanels
import HubBoundary

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

theorem three_separate (Z : Finset ↥C) (n : (nonContacts C).card ≤ 4)
    (ind : ∀ U ∈ Z, ∀ V ∈ Z, U ≠ V → ¬ Neighbors U V) (three : Z.card = 3) : False := by
  classical
  let diag := Z.image (fun U => (U,U))
  have inc : Z ×ˢ Z ⊆ diag ∪ nonContacts C := by
    rintro ⟨U,V⟩ h
    obtain ⟨a,b⟩ := Finset.mem_product.mp h
    by_cases e : U = V
    · subst V
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨U,a,rfl⟩)
    exact Finset.mem_union_right _ (missing_pair.mpr ⟨e,ind _ a _ b e⟩)
  have t := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  have k : diag.card ≤ Z.card := Finset.card_image_le
  rw [Finset.card_product,three] at t
  omega

theorem six_conflict (s : Surface K B) (m : Mesh K B C) (ten : B.card = 10)
    (six : C.card = 6) (P : ↥C → Prop)
    (ind : ∀ U V, Neighbors U V → P U → P V → False)
    (edge : ∀ U V, U ≠ V → ¬ Neighbors U V → P U) : False := by
  classical
  have g := missing_bound s m
  rw [six,ten] at g
  have big : (Finset.univ : Finset ↥C).card = 6 := by rw [Finset.card_univ,Fintype.card_coe,six]
  obtain ⟨A,a⟩ : ∃ A : ↥C, P A := by
    by_contra! n
    have bound := clique_bound s m Finset.univ (fun U _ V _ ne =>
      by_contra fun miss => n U (edge U V ne miss))
    omega
  let T := (Finset.univ : Finset ↥C).erase A
  have size : T.card = 5 := by unfold T; rw [Finset.card_erase_of_mem (Finset.mem_univ A),big]
  have bound : T.card ≤ 4 := by
    apply clique_bound s m
    intro U u V v ne
    by_contra miss
    have p := edge U V ne miss
    have q := edge V U ne.symm (fun h => miss (other m h))
    let Z : Finset ↥C := {A,U,V}
    have all (W) (h : W ∈ Z) : P W := by
      simp only [Z,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact a
      · exact p
      · exact q
    apply three_separate Z (by omega) (fun X b Y c _ t => ind _ _ t (all X b) (all Y c))
    have au := (Finset.mem_erase.mp u).1.symm
    have av := (Finset.mem_erase.mp v).1.symm
    simp [Z,au,av,ne]
  omega

/-- Even without global convexity a local strict rise cannot agree
with a single affine function along this entire boundary. -/
theorem six_no_row (s : Surface K B) (m : Mesh K B C) (ten : B.card = 10)
    (six : C.card = 6) (r : Rise L) (f : X → ℝ) (af : Aff f)
    (trace : ∀ U : ↥C, ∀ x ∈ U.val, x ∈ frontier K → L U x = f x) : False := by
  refine six_conflict s m ten six (fun U => L U = f)
    (fun U V e a b => r.distinct_rows m e (a.trans b.symm)) ?_
  intro A D ne miss
  obtain ⟨S,T,a,b,n,p,q⟩ := two_exterior s m six ne miss
  exact two_facet_rows m A a b n (r.aff A) af
    (fun x h => trace A x (a.1.2.2.2.1 h) (p h))
    (fun x h => trace A x (b.1.2.2.2.1 h) (q h))

end PolyHex.Prescribed.Unnumbered.Lift.Across
