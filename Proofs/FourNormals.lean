import EdgeExceptions
import RadonFinite

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {L : Tuple → X →ₗ[ℝ] ℝ} {z : X}

theorem room_open (B : Finset Tuple) (L : Tuple → X →ₗ[ℝ] ℝ) : IsOpen (Room B L) :=
  B.finite_toSet.isOpen_biInter fun v _ =>
    isOpen_lt (L v).continuous_of_finiteDimensional continuous_const

theorem NormalList.visible (g : NormalList K B L) (d : PL.ClosedBody K) (s : Surface K B) :
    Cone.Visible K z ↔ z ∈ Room B L := by
  constructor
  · intro h
    exact room_iff.mpr fun v a => (g _ a).necessary d.compact.isClosed s a h
  intro h
  exact Visibility.visible_of_exceptions d.compact.isClosed d.solid (room_open B L) h
    (fun _ m => g.regular d.compact.isClosed s m)

theorem NormalList.has_kernel (g : NormalList K B L) (d : PL.ClosedBody K)
    (m : K.Nonempty) (s : Surface K B) : HasKernel K ↔ (Room B L).Nonempty := by
  constructor
  · rintro ⟨_,_,⟨x,h⟩,_,f⟩
    exact ⟨x,(g.visible d s).mp (f x h)⟩
  intro e
  have v : ∀ x ∈ Room B L, Cone.Visible K x := fun _ h => (g.visible d s).mpr h
  obtain ⟨y,k⟩ := m
  refine ⟨_,room_open B L,e,?_,v⟩
  intro x h
  exact interior_subset (show x ∈ interior K from by simpa using v x h y k 0 (by simp))

theorem room_four : (Room B L).Nonempty ↔ FourSides B L := by
  constructor
  · rintro ⟨x,k⟩ I sub _
    exact ⟨x,room_iff.mpr fun v a => room_iff.mp k _ (sub a)⟩
  intro h
  apply Convex.helly_theorem' (𝕜 := ℝ) (F := StrictSide L) (s := B)
  · intro v _
    exact convex_halfSpace_lt (L v).isLinear _
  intro I u c
  rw [Module.finrank_pi,Fintype.card_fin] at c
  exact h I u c

theorem NormalList.four (g : NormalList K B L) (d : PL.ClosedBody K)
    (m : K.Nonempty) (s : Surface K B) : HasKernel K ↔ FourSides B L :=
  (g.has_kernel d m s).trans room_four

theorem obstruction_four (d : PL.ClosedBody K) (m : K.Nonempty) (s : Surface K B)
    (g : NormalList K B L) (h : ¬ HasKernel K) :
    ∃ I : Finset Tuple, I ⊆ B ∧ I.card ≤ 4 ∧ ∀ x, ∃ v ∈ I, L v (v 0) ≤ L v x := by
  have n : ¬ FourSides B L := mt (g.four d m s).mpr h
  unfold FourSides at n
  simp only [not_forall,exists_prop,not_nonempty_iff_eq_empty] at n
  obtain ⟨I,u,c,e⟩ := n
  refine ⟨I,u,c,?_⟩
  intro x
  by_contra! r
  have k : x ∈ Room I L := room_iff.mpr r
  exact (show x ∈ (∅ : Set X) from e.subset k).elim

end PolyHex.Prescribed.Unnumbered
