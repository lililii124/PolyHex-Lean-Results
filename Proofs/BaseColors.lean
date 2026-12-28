import ApertureColors
import JoinedRings
namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme Gluing.Counts
open LocalScheme.Patch (original colorTA colorTB colorPA ordinary tone_at)
noncomputable section
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (p : Plan Q)

def ink (x : X) : Bool := by
  classical
  exact if x ∈ frontier K then p.order.color x else false

theorem ink_corner (i b j) : p.ink (p.v i b j) = decide (j.val % 2 = 1) := by
  have hx : p.v i b j ∈ frontier K := (Q.skin _).mpr
    ⟨p.index i b,subset_convexHull ℝ _ (mem_range_self (readAt (p.order.reading (i,b)) j))⟩
  simpa only [ink,if_pos hx] using (show p.order.color (p.v i b j) = _ from p.order.label (i,b) j)

theorem ink_inside {x} (hx : x ∈ interior K) : p.ink x = false := by
  have no : x ∉ frontier K := fun h => h.2 hx
  simp only [ink,if_neg no]

theorem ink_mid (d : Domain K) (i) : p.ink (p.mid i) = false := by
  have sub : p.f.body (p.index i true) ⊆ K :=
    (subset_iUnion p.f.body _).trans (p.f.total d).1.subset
  exact p.ink_inside (interior_mono sub (p.inner i))

theorem ink_top (i : Fin F) : p.ink p.f.z = false :=
  p.ink_inside ((p.f.local_peak i).inside i (mem_singleton i))

theorem reverse_corner (i) (j : Fin 4) :
    p.rightBase i j.castSucc = p.v i true (-j) := by
  have w : ∀ r j, readAt (reverse r) j = readAt r (-j) := by decide
  rw [v,corner,← w]
  fin_cases j <;> rfl

theorem ink_left (i) (j : Fin 5) :
    (pyramidColor j.val == 1) = p.ink (p.leftBase i j) := by
  fin_cases j
  · exact (p.ink_corner i false 0).symm
  · exact (p.ink_corner i false 1).symm
  · exact (p.ink_corner i false 2).symm
  · exact (p.ink_corner i false 3).symm
  · exact (p.ink_top (p.index i false)).symm

theorem ink_right (d : Domain K) (i) (j : Fin 5) :
    (pyramidColor j.val == 1) = p.ink (p.rightBase i j) := by
  have w (k : Fin 4) := (congrArg p.ink (p.reverse_corner i k)).trans (p.ink_corner i true (-k))
  fin_cases j
  · exact (w 0).symm
  · exact (w 1).symm
  · exact (w 2).symm
  · exact (w 3).symm
  · exact (p.ink_mid d i).symm

theorem ink_alpha (d : Domain K) (i) (j : Fin 4) :
    (passageColor 2 j.val == 1) = p.ink (p.alpha i j) := by
  fin_cases j
  · exact p.ink_left i 0
  · exact p.ink_left i 4
  · exact p.ink_left i 1
  · exact p.ink_right d i 4

theorem ink_beta (d : Domain K) (i) (j : Fin 4) :
    (passageColor 3 j.val == 1) = p.ink (p.beta i j) := by
  fin_cases j
  · exact p.ink_right d i 0
  · exact p.ink_right d i 4
  · exact p.ink_left i 4
  · exact p.ink_right d i 1

theorem ink_plain (d : Domain K) (i b) :
    (ordinary (p.plain_place i b).1).Original p.ink := by
  refine original (q := p.plain i b) rfl ?_
  intro j
  have a := tone_at (ordinary (p.plain_place i b).1) j.val j.isLt
  change (ordinary (p.plain_place i b).1).tone (LocalScheme.Patch.expand (p.plain i b) j.val) =
    (passageColor 3 j.val == 1) at a
  rw [LocalScheme.Patch.expand,dif_pos j.isLt] at a
  rw [a]
  fin_cases j
  · exact (p.ink_mid d i).symm
  · exact (p.ink_top (p.index i true)).symm
  · exact (p.ink_corner i true 2).symm
  · cases b
    · exact (p.ink_corner i true 1).symm
    · exact (p.ink_corner i true 3).symm

variable {p}

theorem original_colors (D : p.Charts) (d : Domain K) (u : BatchId F) :
    (patches D u).Original p.ink := by
  obtain ⟨i,k⟩ := u
  fin_cases k
  · exact original (D i).l.hull fun j => (colorPA (D i).l j).trans (p.ink_left i j)
  · exact original (D i).a.hull fun j => (colorTA (D i).a j).trans (p.ink_alpha d i j)
  · exact original (D i).b.hull fun j => (colorTB (D i).b j).trans (p.ink_beta d i j)
  · exact original (D i).r.hull fun j => (colorPA (D i).r j).trans (p.ink_right d i j)
  · exact p.ink_plain d i false
  · exact p.ink_plain d i true

end
end PolyHex.Prescribed.Unnumbered.Pairing.Plan
