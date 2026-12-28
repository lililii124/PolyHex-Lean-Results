import BlockNeighbors
import ApertureCover
namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (p : Plan Q)

inductive Forward : BatchId F → BatchId F → Prop
  | start (i) : Forward (i,0) (i,1)
  | middle (i) : Forward (i,1) (i,2)
  | finish (i) : Forward (i,2) (i,3)

def Joined (u v : BatchId F) := Forward u v ∨ Forward v u

theorem Joined.swap {u v : BatchId F} (h : Joined u v) : Joined v u := h.symm

theorem Joined.distinct {u v : BatchId F} (h : Joined u v) : u ≠ v := by
  rcases h with h|h <;> cases h <;> simp

def inbound (x : Fin 4 → X) : Fin 3 → X := ![x 0,x 1,x 2]
def outbound (x : Fin 4 → X) : Fin 3 → X := ![x 0,x 1,x 3]
def exit5 (x : Fin 5 → X) : Fin 3 → X := ![x 0,x 1,x 4]

theorem ranks {x : Fin 4 → X} (h : AffineIndependent ℝ x) :
    AffineIndependent ℝ (inbound x) ∧ AffineIndependent ℝ (outbound x) := by
  have sub (j : Fin 3 → Fin 4) (hj : ∀ a b, j a = j b → a = b) :
      AffineIndependent ℝ (x ∘ j) :=
    h.comp_embedding (⟨j,fun {a b} => hj a b⟩ : Fin 3 ↪ Fin 4)
  have a : inbound x = x ∘ (![0,1,2] : Fin 3 → Fin 4) := by funext i;fin_cases i <;> rfl
  have b : outbound x = x ∘ (![0,1,3] : Fin 3 → Fin 4) := by funext i;fin_cases i <;> rfl
  rw [a,b]
  exact ⟨sub _ (by decide),sub _ (by decide)⟩

private theorem apex (a b c : X) :
    peak c (segment ℝ a b) = Aperture.tri a b c := by
  rw [peak,← convexHull_pair,PyramidFaces.insert_hull,← Aperture.rotate c a b]
  rfl

def alpha (i) := passA (p.leftBase i) (p.rightBase i)
def beta (i) := passB (p.leftBase i) (p.rightBase i)

theorem start_gate (d : Domain K) (i) :
    p.block (i,0) ∩ p.block (i,1) = Tri (inbound (p.alpha i)) ∧
    Tri (inbound (p.alpha i)) = Tri (exit5 (p.leftBase i)) := by
  change p.piece i none ∩ p.piece i (some (some 0)) = _ ∧ _
  rw [p.first d,apex,Tri,Tri,Aperture.tri_range,Aperture.tri_range]
  change Aperture.tri (p.v i true 0) (p.v i true 1) p.f.z =
    Aperture.tri (p.v i false 0) p.f.z (p.v i false 1) ∧
    Aperture.tri (p.v i false 0) p.f.z (p.v i false 1) =
      Aperture.tri (p.v i false 0) (p.v i false 1) p.f.z
  have h (j) (hj : j < (2:Fin 4)) : p.v i false j = p.v i true j := p.order.fixed _ _ hj
  rw [h 0 (by decide),h 1 (by decide)]
  exact ⟨Aperture.flip _ _ _,Aperture.flip _ _ _⟩

theorem mid_gate (d : Domain K) (i) :
    p.block (i,1) ∩ p.block (i,2) = Tri (outbound (p.alpha i)) ∧
    Tri (outbound (p.alpha i)) = Tri (inbound (p.beta i)) := by
  change p.piece i (some (some 0)) ∩ p.piece i (some (some 3)) = _ ∧ _
  rw [p.second d,apex,Tri,Tri,Aperture.tri_range,Aperture.tri_range]
  change Aperture.tri p.f.z (p.v i true 0) (p.mid i) =
    Aperture.tri (p.leftBase i 0) p.f.z (p.mid i) ∧
    Aperture.tri (p.leftBase i 0) p.f.z (p.mid i) =
      Aperture.tri (p.rightBase i 0) (p.mid i) p.f.z
  have e : p.leftBase i 0 = p.v i true 0 := p.order.fixed _ _ (by decide)
  rw [← p.marked i,e]
  exact ⟨Aperture.first _ _ _,Aperture.flip _ _ _⟩

theorem finish_gate (i) :
    p.block (i,2) ∩ p.block (i,3) = Tri (outbound (p.beta i)) ∧
    Tri (outbound (p.beta i)) = Tri (exit5 (p.rightBase i)) := by
  change p.piece i (some (some 3)) ∩ p.piece i (some none) = _ ∧ _
  rw [p.third,apex,Tri,Tri,Aperture.tri_range,Aperture.tri_range]
  change Aperture.tri (p.v i true 3) (p.v i true 0) (p.mid i) =
    Aperture.tri (p.rightBase i 0) (p.mid i) (p.rightBase i 1) ∧
    Aperture.tri (p.rightBase i 0) (p.mid i) (p.rightBase i 1) =
      Aperture.tri (p.rightBase i 0) (p.rightBase i 1) (p.mid i)
  have m : p.rightBase i 0 = p.v i true 0 := (p.marked i).symm.trans
    (p.order.fixed i 0 (by decide))
  have w : p.rightBase i 1 = p.v i true 3 :=
    congrArg (Q.quad (p.index i true)).v (reverse_one _)
  rw [m,w]
  exact ⟨Aperture.rotate _ _ _,Aperture.flip _ _ _⟩

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
