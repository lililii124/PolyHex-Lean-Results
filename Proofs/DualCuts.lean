import GridBits
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Cubical Finset
variable {K : Set X} {F q : ℕ} (Q : Grid K F q)

def rim (i : Fin F) : Finset (Fin q) := univ.image (Q.face_edge i)

def Adj (i j : Fin F) : Prop :=
  i ≠ j ∧ ∃ e, e ∈ rim Q i ∧ e ∈ rim Q j

theorem adjacent_symm : Symmetric (Adj Q) := by
  rintro i j ⟨ne,e,s,t⟩
  exact ⟨ne.symm,e,t,s⟩

theorem mem_rim (i e) : e ∈ rim Q i ↔ ∃ k, Q.face_edge i k = e := by
  simp only [rim,mem_image,mem_univ,true_and]

theorem rim_card (i) : (rim Q i).card = 4 := by
  rw [rim,card_image_of_injective _ (Q.distinct i),card_univ,Fintype.card_fin]

def uses (A : Finset (Fin F)) (e : Fin q) := A.filter fun i => e ∈ rim Q i

def cut (A : Finset (Fin F)) := univ.filter fun e => (uses Q A e).card = 1

theorem two (e) : ∃ i j, i ≠ j ∧ ∀ k, e ∈ rim Q k ↔ k = i ∨ k = j := by
  obtain ⟨i,j,ne,h⟩ := Q.twice e
  exact ⟨i,j,ne,fun k => (mem_rim Q k e).trans (h k)⟩

theorem uses_bound (A e) : (uses Q A e).card ≤ 2 := by
  obtain ⟨i,j,_,h⟩ := two Q e
  have sub : uses Q A e ⊆ {i,j} := by
    intro k hk
    rw [mem_insert,mem_singleton]
    exact (h k).mp (mem_filter.mp hk).2
  exact (card_le_card sub).trans card_le_two

theorem cut_iff (A e) : e ∈ cut Q A ↔
    ∃ i ∈ A, ∃ j ∉ A, e ∈ rim Q i ∧ e ∈ rim Q j := by
  have out (i j) (hi : i ∈ A) (hj : j ∉ A) (ri : e ∈ rim Q i) (rj : e ∈ rim Q j) :
      uses Q A e = {i} := by
    ext k
    rw [uses,mem_filter,mem_singleton]
    refine ⟨fun h => ?_,by rintro rfl;exact ⟨hi,ri⟩⟩
    have ne : i ≠ j := fun eq => hj (eq ▸ hi)
    have no : k ≠ j := fun eq => hj (eq ▸ h.1)
    obtain ⟨a,b,_,p⟩ := two Q e
    rcases (p i).mp ri with rfl|rfl <;> rcases (p j).mp rj with rfl|rfl <;>
      rcases (p k).mp h.2 with rfl|rfl <;> first | rfl | exact (no rfl).elim | exact (ne rfl).elim
  rw [cut,mem_filter,and_iff_right (mem_univ _),card_eq_one]
  constructor
  · rintro ⟨i,eq⟩
    have h : i ∈ uses Q A e := eq.symm ▸ mem_singleton_self _
    obtain ⟨hi,ri⟩ := mem_filter.mp h
    obtain ⟨a,b,ne,p⟩ := two Q e
    have choose (j) (d : j ≠ i) (m : e ∈ rim Q j) : j ∉ A :=
      fun a => d (mem_singleton.mp (eq ▸ (mem_filter.mpr ⟨a,m⟩ : j ∈ uses Q A e)))
    refine ⟨i,hi,?_⟩
    rcases (p i).mp ri with rfl|rfl
    · have m := (p b).mpr (Or.inr rfl)
      exact ⟨b,choose _ ne.symm m,ri,m⟩
    · have m := (p a).mpr (Or.inl rfl)
      exact ⟨a,choose _ ne m,ri,m⟩
  · rintro ⟨i,hi,j,hj,ri,rj⟩
    exact ⟨i,out i j hi hj ri rj⟩

private theorem parity_sum {α : Type} (S : Finset α) (u v : α → ℕ)
    (h : ∀ i, u i % 2 = v i % 2) : (∑ i ∈ S, u i) % 2 = (∑ i ∈ S, v i) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s m ih =>
    rw [sum_insert m,sum_insert m]
    have := h a
    omega

theorem cut_parity (A) (w : Fin q → ℕ) (h : ∀ i, (∑ e ∈ rim Q i, w e) % 2 = 0) :
    (∑ e ∈ cut Q A, w e) % 2 = 0 := by
  have total (e) : (uses Q A e).card * w e =
      ∑ i ∈ A, if e ∈ rim Q i then w e else 0 := by
    rw [uses,← sum_filter,sum_const,smul_eq_mul]
  rw [cut,sum_filter]
  refine (parity_sum _ _ (fun e => (uses Q A e).card * w e) ?_).trans ?_
  · intro e
    have le := uses_bound Q A e
    have cases : (uses Q A e).card = 0 ∨ (uses Q A e).card = 1 ∨ (uses Q A e).card = 2 := by omega
    rcases cases with k|k|k <;> simp [k,Nat.mul_mod]
  · simp_rw [total]
    rw [sum_comm]
    have row (i) : (∑ e, if e ∈ rim Q i then w e else 0) % 2 = (0:ℕ) % 2 := by
      rw [← sum_filter,show univ.filter (fun e => e ∈ rim Q i) = rim Q i by ext; simp]
      exact h i
    exact (parity_sum A _ (fun _ => 0) row).trans (by simp)

open scoped Classical in
theorem vertex_weight (p : X) (i) :
    (∑ e ∈ rim Q i, if p ∈ Q.edgePair e then 1 else 0 : ℕ) % 2 = 0 := by
  classical
  rw [rim,sum_image (Q.distinct i).injOn]
  have cell (k) : p ∈ Q.edgePair (Q.face_edge i k) ↔
      p = (Q.quad i).v k ∨ p = (Q.quad i).v (k+1) := by
    change p ∈ ({(Q.edges (Q.face_edge i k)).1,(Q.edges (Q.face_edge i k)).2} : Set X) ↔ _
    rcases Q.ends i k with r|r
    · simp [r]
    · simp [r,or_comm]
  by_cases hit : ∃ k, p = (Q.quad i).v k
  · obtain ⟨k,rfl⟩ := hit
    simp_rw [cell,(Q.quad i).inj.eq_iff]
    exact (by decide : ∀ a : Fin 4, (∑ j : Fin 4, if a = j ∨ a = j+1 then 1 else 0 : ℕ) % 2 = 0) k
  · push_neg at hit
    simp [cell,hit]

theorem at_least_four (A) (ne : (cut Q A).Nonempty) : 4 ≤ (cut Q A).card := by
  classical
  have ev := cut_parity Q A (fun _ => 1) (by simp [rim_card])
  simp only [sum_const,smul_eq_mul,mul_one] at ev
  have pos := card_pos.mpr ne
  by_contra no
  obtain ⟨e,f,d,s⟩ := card_eq_two.mp (show (cut Q A).card = 2 by omega)
  refine d (Q.edgePair.injective ?_)
  ext p
  have h := cut_parity Q A (fun j => if p ∈ Q.edgePair j then 1 else 0) (vertex_weight Q p)
  rw [s,sum_pair d] at h
  by_cases u : p ∈ Q.edgePair e <;> by_cases v : p ∈ Q.edgePair f <;> simp [u,v] at h ⊢

end PolyHex.Prescribed.Unnumbered.Pairing
