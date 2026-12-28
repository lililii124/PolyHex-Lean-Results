import RingTrace
import SideExclusion
import SelectedRest

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical LocalScheme
open TetPassage (entry exit)

namespace LocalScheme.Patch

def Shared (A B : Patch) (x : X) :=
  ∃ W : Set X, x ∈ W ∧ A.FaceAt W ∧ B.FaceAt W

theorem Shared.flip {A B : Patch} {x} (h : A.Shared B x) : B.Shared A x := by
  obtain ⟨W,m,a,b⟩ := h
  exact ⟨W,m,b,a⟩

theorem share_ring {A B : Patch} {e f : Pairing.Chart} {t u : Fin 3 → X}
    {x : X} (a : A.Ring e t) (b : B.Ring f u)
    (agree : Aperture.Aligned e.toLinearMap f.toLinearMap t (Aperture.swap u))
    (hx : x ∈ ⋃ j, Projection.F e.toLinearMap '' Aperture.ring t j) : A.Shared B x := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact ⟨_,hj,a j,by rw [agree.ring_swap];exact b _⟩

theorem reverse_ring {e f : Pairing.Chart} {t u : Fin 3 → X}
    {x : X} (agree : Aperture.Aligned e.toLinearMap f.toLinearMap t (Aperture.swap u))
    (hx : x ∈ ⋃ j, Projection.F f.toLinearMap '' Aperture.ring u j) :
    x ∈ ⋃ j, Projection.F e.toLinearMap '' Aperture.ring t j := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨k,hk⟩ := agree.rings_swap.symm.subset (mem_range_self j)
  exact mem_iUnion.mpr ⟨k,hk.symm.subset hj⟩

end LocalScheme.Patch

namespace Pairing.Plan
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)

theorem meet_skin (d : Domain K) {u v : BatchId F} {S : Set X}
    (h : Joined u v) (eq : p.block u ∩ p.block v = S) :
    S ⊆ frontier (patches D u).P := by
  rw [on_block D d,← eq]
  exact fun _ hx => ⟨subset_closure hx.1,fun hi => h.distinct (p.block_private d hi hx.2)⟩

theorem both_blocks (d : Domain K) {u v} {x : X}
    (h : x ∈ (patches D u).R ∩ (patches D v).R) : x ∈ p.block u ∩ p.block v :=
  ⟨(on_block D d u).subset ((patches D u).sub h.1),
    (on_block D d v).subset ((patches D v).sub h.2)⟩

theorem enter_ring (d : Domain K) (i) {x}
    (h : x ∈ (patches D (i,0)).R ∩ (patches D (i,1)).R) :
    x ∈ ⋃ j, Projection.F (D i).left.toLinearMap '' Aperture.ring Turns.exitTri j := by
  have eq := (p.start_gate d i).1
  have tr := (tube_traces (D i).a (p.passage_a i).1).1
  have s := meet_skin D d (Or.inr (.start i)) ((inter_comm _ _).trans eq)
  exact LocalScheme.Patch.reverse_ring (D i).enter
    (tr s ⟨h.2,eq.subset (both_blocks D d h)⟩)

theorem middle_ring (d : Domain K) (i) {x}
    (h : x ∈ (patches D (i,1)).R ∩ (patches D (i,2)).R) :
    x ∈ ⋃ j, Projection.F (D i).first.toLinearMap '' Aperture.ring (exit false) j := by
  have eq := (p.mid_gate d i).1
  have tr := (tube_traces (D i).a (p.passage_a i).1).2
  have s := meet_skin D d (Or.inl (.middle i)) eq
  exact tr s ⟨h.1,eq.subset (both_blocks D d h)⟩

theorem leave_ring (d : Domain K) (i) {x}
    (h : x ∈ (patches D (i,2)).R ∩ (patches D (i,3)).R) :
    x ∈ ⋃ j, Projection.F (D i).last.toLinearMap '' Aperture.ring (exit false) j := by
  have eq := (p.finish_gate i).1
  have tr := (tube_traces (D i).b (p.passage_b i).1).2
  have s := meet_skin D d (Or.inl (.finish i)) eq
  exact tr s ⟨h.1,eq.subset (both_blocks D d h)⟩

open LocalScheme.Patch (share_ring ringA ringB ringPA)
theorem shared_forward (d : Domain K) {u v}
    (f : Forward u v) (x) (hx : x ∈ (patches D u).R ∩ (patches D v).R) :
    (patches D u).Shared (patches D v) x := by
  cases f with
  | start i =>
    exact share_ring (ringPA (D i).l.positive) (ringA (D i).a.positive).1
      (D i).enter (enter_ring D d i hx)
  | middle i =>
    exact share_ring (ringA (D i).a.positive).2 (ringB (D i).b.positive).1
      (D i).middle (middle_ring D d i hx)
  | finish i =>
    exact share_ring (ringB (D i).b.positive).2 (ringPA (D i).r.positive)
      (D i).leave (leave_ring D d i hx)

/-- All residual tetrahedra in distinct coarse pieces meet along common faces. -/
theorem conforming (d : Domain K) : Conforming (patches D) := by
  intro u v ne i j
  apply (patches D u).C.meet_of_shared (patches D v).C _ i j
  intro x hx
  by_cases h : Joined u v
  · rcases h with f|f
    · exact shared_forward D d f x hx
    · exact (shared_forward D d f x ⟨hx.2,hx.1⟩).flip
  have a := intact D d u v ne h
  have b := intact D d v u ne.symm (fun e => h e.swap)
  rw [inter_comm] at b
  exact ⟨_,both_blocks D d hx,a,b⟩

end Pairing.Plan
end PolyHex.Prescribed.Unnumbered
