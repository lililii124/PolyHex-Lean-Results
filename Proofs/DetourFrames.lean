import PairDetour
import TetPassage
import TurnBands

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical Frame
noncomputable section

abbrev Chart := Projection.H ≃ₗ[ℝ] Projection.H

def crossing (x : Fin 5 → X) :=
  (openSegment ℝ (x 0) (x 2) ∩ openSegment ℝ (x 1) (x 3)).Nonempty

def passA (x y : Fin 5 → X) : Fin 4 → X := ![x 0,x 4,x 1,y 4]
def passB (x y : Fin 5 → X) : Fin 4 → X := ![y 0,y 4,x 4,y 1]

def denA (w v : Fin 5 → ℝ) : Fin 4 → ℝ := ![w 0,w 4,w 1,v 4]
def denB (w v : Fin 5 → ℝ) : Fin 4 → ℝ := ![v 0,v 4,w 4,v 1]

/-- Common denominators on all three interfaces, respecting the order of the
unshifted aperture on either side. -/
structure Frames (x y : Fin 5 → X) where
  left : Chart
  right : Chart
  first : Chart
  last : Chart
  w : Fin 5 → ℝ
  v : Fin 5 → ℝ
  mark : x 0 = y 0
  same : w 0 = v 0
  l : Realizes left.toLinearMap referencePyramid x w
  r : Realizes right.toLinearMap referencePyramid y v
  a : Realizes first.toLinearMap referenceTetra (passA x y) (denA w v)
  b : Realizes last.toLinearMap referenceTetra (passB x y) (denB w v)

variable {x y : Fin 5 → X}

theorem frames (h : x 0 = y 0)
    (ix : AffineIndependent ℝ (framePart x)) (cx : crossing x)
    (iy : AffineIndependent ℝ (framePart y)) (cy : crossing y)
    (ia : AffineIndependent ℝ (passA x y)) (ib : AffineIndependent ℝ (passB x y)) :
    Nonempty (Frames x y) := by
  obtain ⟨w,l,_,hl⟩ := from_reference_pyramid x ix cx 1 one_pos
  obtain ⟨v,r,_,hr⟩ := from_reference_pyramid y iy cy 1 one_pos
  obtain ⟨t,s,_,hs,eq,_⟩ := match_one_weight hr 0 _ (hl.weights 0)
  let u := apexWeight w 1
  let z := fun i => t * apexWeight v 1 i
  have same : u 0 = z 0 := eq.symm.trans (hs.denominators 0)
  have p : ∀ i, 0 < denA u z i := by
    intro i
    fin_cases i
    · exact hl.weights 0
    · exact hl.weights 4
    · exact hl.weights 1
    · exact hs.weights 4
  have q : ∀ i, 0 < denB u z i := by
    intro i
    fin_cases i
    · exact hs.weights 0
    · exact hs.weights 4
    · exact hl.weights 4
    · exact hs.weights 1
  obtain ⟨a,ha⟩ := from_reference_tetra _ ia _ p
  obtain ⟨b,hb⟩ := from_reference_tetra _ ib _ q
  exact ⟨⟨l,s,a,b,u,z,h,same,hl,hs,ha,hb⟩⟩

namespace Frames
variable (D : Frames x y)

theorem enter :
    Aperture.Aligned D.left.toLinearMap D.first.toLinearMap
      Turns.exitTri (Aperture.swap (TetPassage.entry false)) := by
  have a := Aperture.Aligned.of_realizes D.l D.a ![0,1,4] ![0,2,1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  have eq : referencePyramid ∘ (![0,1,4] : Fin 3 → Fin 5) = Turns.exitTri := by
    funext i; fin_cases i <;> rfl
  have e : referenceTetra ∘ (![0,2,1] : Fin 3 → Fin 4) =
      Aperture.swap (TetPassage.entry false) := by funext i; fin_cases i <;> rfl
  rwa [eq,e] at a

theorem middle :
    Aperture.Aligned D.first.toLinearMap D.last.toLinearMap
      (TetPassage.exit false) (Aperture.swap (TetPassage.entry false)) := by
  have a := Aperture.Aligned.of_realizes D.a D.b ![0,1,3] ![0,2,1]
    (by intro i; fin_cases i; exact D.mark; rfl; rfl)
    (by intro i; fin_cases i; exact D.same; rfl; rfl)
  have eq : referenceTetra ∘ (![0,1,3] : Fin 3 → Fin 4) = TetPassage.exit false := by
    funext i; fin_cases i <;> rfl
  have e : referenceTetra ∘ (![0,2,1] : Fin 3 → Fin 4) =
      Aperture.swap (TetPassage.entry false) := by funext i; fin_cases i <;> rfl
  rwa [eq,e] at a

theorem leave :
    Aperture.Aligned D.last.toLinearMap D.right.toLinearMap
      (TetPassage.exit false) (Aperture.swap Turns.exitTri) := by
  have a := Aperture.Aligned.of_realizes D.b D.r ![0,1,3] ![0,4,1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  have eq : referenceTetra ∘ (![0,1,3] : Fin 3 → Fin 4) = TetPassage.exit false := by
    funext i; fin_cases i <;> rfl
  have e : referencePyramid ∘ (![0,4,1] : Fin 3 → Fin 5) =
      Aperture.swap Turns.exitTri := by funext i; fin_cases i <;> rfl
  rwa [eq,e] at a

end Frames
end
end PolyHex.Prescribed.Unnumbered.Pairing
