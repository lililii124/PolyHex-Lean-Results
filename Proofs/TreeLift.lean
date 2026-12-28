import CutHeights
import BoundaryHeights
import FreeRows

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

namespace Across

theorem forest_two (size : C.card ≤ 2) : Forest C := by
  classical
  intro A D h
  have ne := distinct h
  have edge : ({A,D} : Finset ↥C) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_coe,Finset.card_pair ne]
    exact size
  have cases' (V : ↥C) : V = A ∨ V = D := by
    have k : V ∈ ({A,D} : Finset ↥C) := by rw [edge]; exact Finset.mem_univ V
    simpa only [Finset.mem_insert,Finset.mem_singleton] using k
  refine ⟨fun V => decide (V = D),by simp [ne],by simp,?_⟩
  intro U V f _
  rcases cases' U with rfl|rfl <;> rcases cases' V with rfl|rfl
  · exact (distinct f rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (distinct f rfl).elim

theorem solve_cuts (a : Admissible K B) (m : Mesh K B C)
    (cuts : ∀ A D : ↥C, Facet A.val (A.val ∩ D.val) → Cut A D) :
    (∃ C' h, Mesh K B C' ∧ RegularLift K C' h ∧ C'.card ≤ C.card + B.card) ∧
    (∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤ C.card + B.card) := by
  obtain ⟨_,p⟩ := cut_rise m cuts
  obtain ⟨_,r⟩ := p.realize m a.2.2.1 a.1
  exact ⟨Coherent.level a m r,Coherent.side_bound a m r⟩

theorem solve_forest (a : Admissible K B) (m : Mesh K B C) (f : Forest C) :
    (∃ C' h, Mesh K B C' ∧ RegularLift K C' h ∧ C'.card ≤ C.card + B.card) ∧
    (∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤ C.card + B.card) :=
  solve_cuts a m fun A D e => cut_of_bridge m e (f A D e)

theorem solve_two (a : Admissible K B) (m : Mesh K B C) (n : C.card ≤ 2) :
    (∃ C' h, Mesh K B C' ∧ RegularLift K C' h ∧ C'.card ≤ 2 + B.card) ∧
    (∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤ 2 + B.card) := by
  obtain ⟨⟨C',h,g,r,k⟩,⟨Q,q,l⟩⟩ := solve_forest a m (forest_two n)
  exact ⟨⟨C',h,g,r,k.trans (Nat.add_le_add_right n _)⟩,
    ⟨Q,q,l.trans (Nat.add_le_add_right n _)⟩⟩

theorem free_solution (a : Admissible K B) :
    (∃ T g, Mesh K B T ∧ RegularLift K T g) ↔
    ∃ C, Mesh K B C ∧ ∃ g : Geometry B C, Nat.card (FreeRow C) ≤ 96*C.card ∧
      ∃ c : Coefficients C, ∀ i, FreeTest g c i := by
  rw [coherent_iff a]
  constructor
  · rintro ⟨C,h,m,r⟩
    obtain ⟨g,n,iff'⟩ := free_sparse a.1 a.2.2.1 m
    exact ⟨C,m,g,n,iff'.mp ⟨h,r⟩⟩
  · rintro ⟨C,m,g,_,c,p⟩
    obtain ⟨h,r⟩ := (rise_of_checks m g p).realize m a.2.2.1 a.1
    exact ⟨C,h,m,r⟩

end Across

end PolyHex.Prescribed.Unnumbered.Lift
