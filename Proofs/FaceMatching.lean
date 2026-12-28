import PerfectPairing
import DualConnected
namespace PolyHex.Prescribed.Unnumbered
open Cubical Finset

variable {K : Set X} {F q : ℕ} {B : Finset Tuple}

namespace Pairing

variable (Q : Grid K F q)

theorem only_two {e : Fin q} {i j k : Fin F} (ne : i ≠ j)
    (a : e ∈ rim Q i) (b : e ∈ rim Q j) (c : e ∈ rim Q k) : k = i ∨ k = j := by
  obtain ⟨x,y,_,m⟩ := two Q e
  rcases (m i).mp a with rfl|rfl <;> rcases (m j).mp b with rfl|rfl <;>
    rcases (m k).mp c with rfl|rfl <;> first | exact .inl rfl | exact .inr rfl | exact (ne rfl).elim

theorem sphere_criterion (φ : ↥(frontier K) ≃ₜ Shell) (ev : F % 2 = 0) :
    Criterion (Adj Q) univ := by
  intro S P h
  have cross (A) (a : A ∈ P) (e) (m : e ∈ cut Q A) :
      ∃ i ∈ A, ∃ j ∈ S, i ≠ j ∧ e ∈ rim Q i ∧ e ∈ rim Q j := by
    obtain ⟨i,hi,j,hj,r,s⟩ := (cut_iff Q A e).mp m
    have ne : i ≠ j := fun eq => hj (eq ▸ hi)
    have v := h.closed A a i hi j (mem_univ _) ⟨ne,_,r,s⟩
    exact ⟨i,hi,j,v.resolve_left hj,ne,r,s⟩
  have sub : P.biUnion (cut Q) ⊆ S.biUnion (rim Q) := by
    intro e k
    obtain ⟨A,a,m⟩ := mem_biUnion.mp k
    obtain ⟨_,_,j,s,_,_,r⟩ := cross A a e m
    exact mem_biUnion.mpr ⟨j,s,r⟩
  have disj (A) (a : A ∈ P) (D) (d : D ∈ P) (ne : A ≠ D) :
      Disjoint (cut Q A) (cut Q D) := by
    refine disjoint_left.mpr ?_
    intro e u v
    obtain ⟨i,hi,j,s,n,r,t⟩ := cross A a e u
    obtain ⟨k,hk,_,_,_,p,_⟩ := cross D d e v
    rcases only_two Q n r t p with eq|eq
    · exact disjoint_left.mp (h.apart _ a _ d ne) hi (eq ▸ hk)
    · exact (mem_sdiff.mp (h.inside D d hk)).2 (eq.symm ▸ s)
  have big (A) (a : A ∈ P) : 4 ≤ (cut Q A).card := by
    have o := h.odd A a
    apply at_least_four Q
    apply cut_nonempty Q φ A (card_pos.mp (by omega))
    intro eq
    rw [eq,card_univ,Fintype.card_fin,ev] at o
    contradiction
  have bound : (∑ _i ∈ P, 4) ≤ ∑ _j ∈ S, (4 : ℕ) := calc
    _ ≤ ∑ A ∈ P, (cut Q A).card := sum_le_sum big
    _ = (P.biUnion (cut Q)).card := (card_biUnion disj).symm
    _ ≤ (S.biUnion (rim Q)).card := card_le_card sub
    _ ≤ ∑ i ∈ S, (rim Q i).card := card_biUnion_le
    _ = _ := by simp_rw [rim_card]
  simp only [sum_const,smul_eq_mul] at bound
  omega

end Pairing

/-- An involution without fixed points pairing adjacent original faces, using the
same index of a geometric edge in both four-sided face lists. -/
def FacePairs (Q : Grid K F q) : Prop :=
  ∃ m : Fin F → Fin F, ∀ i, m (m i) = i ∧ i ≠ m i ∧
    ∃ j k, Q.face_edge i j = Q.face_edge (m i) k

theorem sphere_pairs (Q : Grid K F q)
    (φ : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : X) 1)) (ev : F % 2 = 0) :
    FacePairs Q := by
  obtain ⟨f,h⟩ := Pairing.of_criterion (Pairing.adjacent_symm Q)
    (by rw [card_univ,Fintype.card_fin]; exact ev) (Pairing.sphere_criterion Q φ ev)
  refine ⟨f,fun i => ?_⟩
  obtain ⟨_,inv,ne,_,e,a,b⟩ := h i (mem_univ _)
  obtain ⟨j,jr⟩ := (Pairing.mem_rim Q i e).mp a
  obtain ⟨k,kr⟩ := (Pairing.mem_rim Q _ e).mp b
  exact ⟨inv,ne,j,k,jr.trans kr.symm⟩

theorem strict_kernel_pairs (d : Domain K) (s : Surface K B)
    (ker : HasKernel K) (ev : B.card % 2 = 0) :
    ∃ q, ∃ Q : Grid K B.card q, Lists Q B ∧ FacePairs Q := by
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨φ⟩ := Radial.kernel_sphere d ker
  exact ⟨q,Q,h,sphere_pairs Q φ ev⟩

end PolyHex.Prescribed.Unnumbered
