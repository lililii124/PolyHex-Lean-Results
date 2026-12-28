import BoundaryTools
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Lift
abbrev Y := X × ℝ

def Aff (l : X → ℝ) : Prop := Continuous l ∧ ∀ x y : X, ∀ a b : ℝ, a+b = 1 →
  l (a • x + b • y) = a * l x + b * l y

def equalizer (P : Set X) (h l : X → ℝ) := {x | x ∈ P ∧ h x = l x}

structure RegularLift (P : Set X) (C : Finset (Set X)) (h : X → ℝ) : Prop where
  cont : ContinuousOn h P
  convex : ConvexOn ℝ P h
  boundary : ∀ x ∈ frontier P, h x = 0
  supports : ∀ A ∈ C, ∃ l, Aff l ∧ (∀ x ∈ P, l x ≤ h x) ∧ equalizer P h l = A

def TrueFacets (P : Set X) (B : Finset Tuple) : Prop :=
  ∀ S, Facet P S ↔ ∃ v ∈ B, S = body v

def Admissible (P : Set X) (B : Finset Tuple) : Prop :=
  Domain P ∧ Surface P B ∧ Convex ℝ P ∧ B.card % 2 = 0 ∧ TrueFacets P B

def SchlegelTarget : Prop :=
  ∀ P B, Admissible P B → ∃ C h, Mesh P B C ∧ RegularLift P C h

def slab (P : Set X) (h : X → ℝ) : Set Y := {z | z.1 ∈ P ∧ h z.1 ≤ z.2 ∧ z.2 ≤ 0}
def graph (l : X → ℝ) (A : Set X) : Set Y := (fun x => (x,l x)) '' A
def top (P : Set X) : Set Y := graph (fun _ => 0) P

def Proper4 (Q S : Set Y) : Prop :=
  S.Nonempty ∧ S ≠ Q ∧ Convex ℝ S ∧ IsExtreme ℝ Q S
def Facet4 (Q S : Set Y) : Prop :=
  Proper4 Q S ∧ ∀ T, Proper4 Q T → S ⊆ T → S = T

abbrev Poset4 (S : Set Y) := {T : Set Y // Convex ℝ T ∧ IsExtreme ℝ S T}
def Poly4 (Q : Set Y) : Prop :=
  (interior Q).Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧ ∃ V : Set Y, V.Finite ∧ Q = convexHull ℝ V

def Almost (P : Set X) (Q : Set Y) : Prop :=
  Poly4 Q ∧ Facet4 Q (top P) ∧ ∀ S, Facet4 Q S → S ≠ top P →
    Nonempty (Poset4 S ≃o FacePoset CubeExample.cube)

def FourTarget : Prop := ∀ P B, Admissible P B → ∃ Q, Almost P Q

def Negative (P : Set X) (h : X → ℝ) : Prop := ∀ x ∈ interior P, h x < 0

end Lift
end PolyHex.Prescribed.Unnumbered
