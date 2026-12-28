import InstalledBands
import RingTrace
import MirrorBandReferences
import MirrorBandSource

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical MirrorBand
open Projection (F H PositiveOn)
noncomputable section

abbrev TetPos (e : Chart) := PositiveOn e.toLinearMap (Tet TetPassage.v)
abbrev PyrPos (e : Chart) := PositiveOn e.toLinearMap Turns.roof

variable {e : Chart}
open TetPassage (entry exit)

theorem tube_pos (h : TetPos e) :
    PositiveOn e.toLinearMap (hull (Aperture.corner (entry false)) (Aperture.corner (exit false))) := by
  rw [tet_hull]
  exact fun _ m => h (TetPassage.subset false m)

def straight (e : Chart) (h : TetPos e) : Band :=
  ⟨(tetData false).place e (tube_pos h),tube e h,
    (tetData false).place_fits e (tube_pos h) (Classical.choice (TetPassage.planes false))
      (by rw [show (Classical.choice (TetPassage.planes false)).certified.cell.body =
            TetPassage.solid false from TetPassage.block_body false]
          exact fun _ m => h (TetPassage.subset false m))⟩

theorem straight_body (h : TetPos e) :
    (straight e h).body = F e.toLinearMap '' TetPassage.solid false := tube_body h

theorem straight_caps (h : TetPos e) :
    (straight e h).cap false = F e.toLinearMap '' Aperture.cap (entry false) ∧
    (straight e h).cap true = F e.toLinearMap '' Aperture.cap (exit false) := tube_caps h

theorem step_pos (h : PyrPos e) (j : Fin 4) :
    PositiveOn e.toLinearMap (hull (Turns.layer false j.castSucc) (Turns.layer false j.succ)) := by
  rw [turn_hull]
  exact fun _ m => h (Turns.band_sub false j m)

theorem plane_pos (h : PyrPos e) (j : Fin 4) :
    PositiveOn e.toLinearMap (Classical.choice (Turns.planes false j)).certified.cell.body :=
  fun _ m => h (Turns.band_sub false j m)

def bend (e : Chart) (h : PyrPos e) (j : Fin 4) : Band :=
  ⟨(turnData false j).place e (step_pos h j),
    (Classical.choice (Turns.planes false j)).certified.map e (plane_pos h j),
    (turnData false j).place_fits e (step_pos h j)
      (Classical.choice (Turns.planes false j)) (plane_pos h j)⟩

theorem bend_body (h : PyrPos e) (j) :
    (bend e h j).body = F e.toLinearMap '' Turns.band false j := rfl

def plate (e : Chart) (j : Fin 5) := F e.toLinearMap '' Turns.plate false j

theorem bend_floor (h : PyrPos e) (j) :
    (bend e h j).cap false = plate e j.castSucc := by
  change (((Classical.choice (Turns.planes false j)).certified.map e
    (plane_pos h j)).face 4).body = _
  rw [SolidHex.map_face,(Classical.choice (Turns.planes false j)).bottom]
  rfl

theorem bend_ceil (h : PyrPos e) (j) :
    (bend e h j).cap true = plate e j.succ := by
  change (((Classical.choice (Turns.planes false j)).certified.map e
    (plane_pos h j)).face 5).body = _
  rw [SolidHex.map_face,(Classical.choice (Turns.planes false j)).top]
  rfl

theorem bend_top (h : PyrPos e) :
    (bend e h 3).cap true = F e.toLinearMap '' Aperture.cap Turns.exitTri := by
  rw [bend_ceil]
  exact congrArg (fun W => F e.toLinearMap '' W) (Turns.plate_last false)

theorem bend_base {g : Quad} {r : Reading} {z w}
    (m : Frame.Realizes e.toLinearMap Frame.referencePyramid (orderedBase g r z) w) :
    (bend e m.positive 0).cap false = g.body := by
  rw [bend_floor]
  change F e.toLinearMap '' Turns.plate false 0 = _
  rw [Turns.plate,Turns.layer_zero]
  have pos : PositiveOn e.toLinearMap (range (fun j : Fin 4 => Frame.referencePyramid j.castSucc)) := by
    rintro _ ⟨j,rfl⟩
    rw [m.denominators];exact m.weights _
  rw [Projection.image_convexHull pos,← range_comp,Quad.body]
  apply congrArg (convexHull ℝ)
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    simp only [Function.comp_apply,m.vertices]
    exact ⟨readAt r j,by fin_cases j <;> rfl⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ := (by decide : ∀ r k, ∃ j, readAt r j = k) r k
    exact ⟨j,(m.vertices _).trans (by fin_cases j <;> rfl)⟩

end
end PolyHex.Prescribed.Unnumbered.Pairing
