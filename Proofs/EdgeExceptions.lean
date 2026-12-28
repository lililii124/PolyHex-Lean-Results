import PanelExtension
import BeltCrossing

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {L : Tuple → X →ₗ[ℝ] ℝ} {z : X}

namespace PanelTest

theorem containing_plane (z : X) (v : Tuple) (i : Fin 4) :
    ∃ M : X →ₗ[ℝ] ℝ, M ≠ 0 ∧ ∀ x ∈ side v i, M x = M z := by
  let q : Fin 4 → X := ![z,v i,v (i+1),z]
  have dep : ¬ AffineIndependent ℝ q := fun h =>
    (by decide : (0 : Fin 4) ≠ 3) (h.injective (show q 0 = q 3 from rfl))
  obtain ⟨M,n,f⟩ := Lift.Belt.plane_of_dependent q dep
  exact ⟨M,n,(convex_hyperplane M.isLinear (M z)).segment_subset (f 1) (f 2)⟩

theorem solo (s : Surface K B) {v} (a : v ∈ B) {x} (h : x ∈ body v)
    (avoid : ∀ i, x ∉ side v i) : x ∈ patch B v := by
  apply inside.mpr
  intro w b m
  by_contra n
  have e := s.meet v a w b (Ne.symm n)
  have k : x ∈ body v ∩ body w := ⟨h,m⟩
  rcases e with q|⟨i,q⟩|⟨i,q⟩
  · exact (show x ∈ (∅ : Set X) from q.subset k).elim
  · have eq := mem_singleton_iff.mp (q.subset k)
    exact avoid i (eq.symm ▸ (left_mem_segment ℝ (v i) (v (i+1))) : x ∈ side v i)
  exact avoid i (q.subset k)

end PanelTest

theorem room_iff : z ∈ Room B L ↔ ∀ v ∈ B, L v z < L v (v 0) := by
  simp only [Room,mem_iInter,StrictSide,mem_setOf_eq]

theorem NormalList.regular (g : NormalList K B L) (cl : IsClosed K) (s : Surface K B)
    (h : z ∈ Room B L) : Visibility.FiniteExceptions K z := by
  choose M n f using fun i : ↥B × Fin 4 => PanelTest.containing_plane z i.1.val i.2
  refine ⟨range M,finite_range M,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact n i
  intro x m t
  obtain ⟨v,a,b⟩ := (s.skin x).mp m
  have off : ∀ i, x ∉ side v i := by
    intro i e
    let j : ↥B × Fin 4 := (⟨v,a⟩,i)
    exact t _ (mem_range_self j) (f j x e)
  obtain ⟨U,o,k,e⟩ := (g _ a).extend cl s a ⟨b,PanelTest.solo s a b off⟩
  exact ⟨U,L v,o,k,by rw [(g _ a).flat x b]; exact room_iff.mp h v a,e⟩

end PolyHex.Prescribed.Unnumbered
