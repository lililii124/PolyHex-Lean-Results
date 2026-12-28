import BandPlacements
import TurnContact

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
open Projection (F)
variable {e : Chart}

theorem bend_trace (h : PyrPos e) (j : Fin 4) :
    (bend e h j).body ∩ frontier (F e.toLinearMap '' Turns.roof) =
      if j = 0 then (bend e h 0).cap false
      else if j = 3 then (bend e h 3).cap true else ∅ := by
  rw [bend_body,← Projection.image_frontier e h Turns.roof_compact,
    ← Projection.image_inter (Projection.injOn_of_homogeneous e.injective h)
      (Turns.band_sub false j) Turns.roof_compact.isClosed.frontier_subset,
    Turns.band_frontier]
  by_cases lo : j = 0
  · rw [if_pos lo,if_pos lo,bend_floor]
    exact congrArg (fun W => F e.toLinearMap '' W) (Turns.plate_zero false).symm
  rw [if_neg lo,if_neg lo]
  by_cases hi : j = 3
  · rw [if_pos hi,if_pos hi,bend_top]
  rw [if_neg hi,if_neg hi,image_empty]

theorem straight_trace (h : TetPos e) :
    (straight e h).body ∩ frontier (F e.toLinearMap '' Tet TetPassage.v) =
      (straight e h).cap false ∪ (straight e h).cap true := by
  have cl : IsCompact (Tet TetPassage.v) := (finite_range _).isCompact_convexHull
  rw [straight_body,← Projection.image_frontier e h cl,
    ← Projection.image_inter (Projection.injOn_of_homogeneous e.injective h)
      (TetPassage.subset false) cl.isClosed.frontier_subset,TetPassage.trace,image_union,
    (straight_caps h).1,(straight_caps h).2]

theorem turn_meet (h : PyrPos e) {j k : Fin 4} (n : j.val + 1 = k.val) :
    (bend e h j).body ∩ (bend e h k).body = plate e j.succ ∧
    (bend e h j).cap true = (bend e h k).cap false := by
  rw [bend_body,bend_body,← Projection.image_inter (Projection.injOn_of_homogeneous e.injective h)
    (Turns.band_sub false j) (Turns.band_sub false k),Turns.next_band false n,
    bend_floor,bend_ceil,show k.castSucc = j.succ from Fin.ext n.symm]
  exact ⟨rfl,rfl⟩

theorem bend_overlap (h : PyrPos e) {j k : Fin 4} (ne : j ≠ k) {x}
    (hj : x ∈ (bend e h j).body) (hk : x ∈ (bend e h k).body) :
    x ∈ interior (F e.toLinearMap '' Turns.roof) ∧
    ∃ a b, x ∈ (bend e h j).cap a ∧ (bend e h j).cap a = (bend e h k).cap b := by
  have step {s t : Fin 4} (n : s.val+1 = t.val)
      (hs : x ∈ (bend e h s).body) (ht : x ∈ (bend e h t).body) :
      x ∈ interior (F e.toLinearMap '' Turns.roof) ∧
      x ∈ (bend e h s).cap true ∧ (bend e h s).cap true = (bend e h t).cap false := by
    obtain ⟨m,f⟩ := turn_meet h n
    have r := m.subset ⟨hs,ht⟩
    have lo : s.succ ≠ 0 := (by decide : ∀ j : Fin 4, j.succ ≠ 0) s
    have hi : s.succ ≠ 4 :=
      (by decide : ∀ i j : Fin 4, i.val+1 = j.val → i.succ ≠ 4) s t n
    have inside := image_mono (f := F e.toLinearMap) (Turns.plate_interior false s.succ lo hi)
    rw [Projection.image_interior e h] at inside
    exact ⟨inside r,(bend_ceil h s).symm.subset r,f⟩
  by_cases f : j.val+1 = k.val
  · have a := step f hj hk
    exact ⟨a.1,true,false,a.2⟩
  by_cases g : k.val+1 = j.val
  · obtain ⟨r,m,v⟩ := step g hk hj
    exact ⟨r,false,true,v.subset m,v.symm⟩
  have gap : j.val+1 < k.val ∨ k.val+1 < j.val := by omega
  have hit : x ∈ (bend e h j).body ∩ (bend e h k).body := ⟨hj,hk⟩
  rw [bend_body,bend_body,← Projection.image_inter (Projection.injOn_of_homogeneous e.injective h)
    (Turns.band_sub false j) (Turns.band_sub false k),
    disjoint_iff_inter_eq_empty.mp (Turns.apart false gap),image_empty] at hit
  exact hit.elim

end PolyHex.Prescribed.Unnumbered.Pairing
