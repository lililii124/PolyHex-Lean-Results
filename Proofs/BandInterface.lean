import BandPoints
import BandPlacements

namespace PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
open Set Cubical MirrorBand TileCert Pairing
open Gluing.Counts (pyramidColor passageColor)
open Projection (F)
noncomputable section
variable (B : Patch) (A : Band)

def Painted := (∀ j, B.tone (A.Y.x j) = striped j) ∧
    (∀ j, B.tone (A.Y.y j) = striped j) ∧ ∀ j, B.tone (A.Y.m j) = true

def ExposedTo := ∀ b i t, ∃ k, Facet (Tet (B.C.v k)) (Tri (A.side b i t))

def FitsBand := B.Painted A ∧ B.ExposedTo A

variable {A B}

theorem node_of_row {x k} (m : x ∈ range (B.C.v k)) : B.Node x := by
  rw [B.place.atRow] at m
  obtain ⟨j,rfl⟩ := m
  exact ⟨_,(B.check _ (List.get_mem B.ts k.val k.isLt)).2.1 j,rfl⟩

theorem Painted.mixed (h : B.Painted A) (b i t) :
    B.tone (A.side b i t 0) = false ∧ B.tone (A.side b i t 1) = true ∧
    B.tone (A.side b i t 2) = true := by
  let z := if b then A.Y.y else A.Y.x
  have hz (j) : B.tone (z j) = striped j := by
    unfold z
    split
    · exact h.2.1 j
    · exact h.1 j
  have rule := (by decide : ∀ i, striped (edgeColumns i).1 = false ∧
    striped (edgeColumns i).2 = true) i
  have a := (hz _).trans rule.1
  have c := (hz _).trans rule.2
  cases t
  · exact ⟨a,c,h.2.2 _⟩
  · exact ⟨a,h.2.2 _,h.2.2 _⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {e : Chart}

theorem fitsBend (h : PyrPos e) (j : Fin 4) :
    (turn e h).FitsBand (bend e h j) := by
  have ca (k i) :
      (turn e h).tone (F e.toLinearMap (Turns.layer false k i)) = striped i := by
    rw [← layer_at]
    have lt := (by decide : ∀ k i, layerId k i < 37) k i
    exact ((turn e h).tone_at (layerId k i) lt).trans
      ((by decide : ∀ k i, (pyramidColor (layerId k i) == 1) = striped i) k i)
  refine ⟨⟨ca j.castSucc,ca j.succ,?_⟩,?_⟩
  · intro i
    have u := (turnData false j).place_mid e (step_pos h j) i
    have m : F e.toLinearMap (physical PA.coords PA.p0 PA.k (midId j i)) =
        (bend e h j).Y.m i := (congrArg _ (mid_at j i)).trans u
    rw [← m]
    have lt := (by decide : ∀ j i, midId j i < 37) j i
    exact ((turn e h).tone_at (midId j i) lt).trans
      ((by decide : ∀ j i, (pyramidColor (midId j i) == 1) = true) j i)
  · have s := PA.geometric_skin.mapRest e h Turns.roof_compact
      (iUnion_subset (Turns.band_sub false))
    intro b i t
    apply s.2
    exact image_mono ((subset_iUnion (fun l : Fin 4 =>
      lateral (Turns.layer false l.castSucc) (Turns.layer false l.succ)
        (if l = 0 then 12 else 1)) j).trans subset_union_right)
      ((turnData false j).place_lateral e (step_pos h j) b i t)

theorem cut_straight (h : TetPos e) (j : Fin 4) :
    F e.toLinearMap (physical TA.coords TA.p0 TA.k (12+j.val)) =
      (straight e h).Y.m j :=
  (congrArg _ (center_at j)).trans ((tetData false).place_mid e (tube_pos h) j)

theorem fitsStraightA (h : TetPos e) : (tunnelA e h).FitsBand (straight e h) := by
  refine ⟨⟨bandInTA h,bandOutTA h,?_⟩,?_⟩
  · intro j
    rw [← cut_straight]
    exact ((tunnelA e h).tone_at (12+j.val) (show 12+j.val < 16 from by omega)).trans
      ((by decide : ∀ j : Fin 4, (passageColor 2 (12+j.val) == 1) = true) j)
  · have s := TA.geometric_skin.mapRest e h (finite_range _).isCompact_convexHull
      (TetPassage.subset false)
    intro b i t
    exact s.2 _ (image_mono subset_union_right
      ((tetData false).place_lateral e (tube_pos h) b i t))

theorem fitsStraightB (h : TetPos e) : (tunnelB e h).FitsBand (straight e h) := by
  refine ⟨⟨bandInTB h,bandOutTB h,?_⟩,?_⟩
  · intro j
    rw [← cut_straight]
    have m : physical TA.coords TA.p0 TA.k (12+j.val) =
        physical TB.coords TB.p0 TB.k (12+j.val) := by fin_cases j <;> rfl
    rw [m]
    exact ((tunnelB e h).tone_at (12+j.val) (show 12+j.val < 16 from by omega)).trans
      ((by decide : ∀ j : Fin 4, (passageColor 3 (12+j.val) == 1) = true) j)
  · have s := TB.geometric_skin.mapRest e h (finite_range _).isCompact_convexHull
      (TetPassage.subset false)
    intro b i t
    exact s.2 _ (image_mono subset_union_right
      ((tetData false).place_lateral e (tube_pos h) b i t))

end
end PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
