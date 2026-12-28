import QualityCenter
import OrdinaryOrders

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical SJ Frame
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable {η : ℝ} {T V : Set FourNodes} {W : Set ℝ} {z : Zoom}

namespace Plan
variable (p : Plan Q) (i : Fin (F/2))

def original := orderedBase (Q.quad (p.index i true)) (reverse (p.order.reading (i,true))) p.f.z

def Sampled (V : Set FourNodes) (z : Zoom) :=
  ∀ i j, z.apply ∘ Volume.children (p.original i) (p.mid i) j ∈ V

theorem mapped (h : p.Sampled V z) :
    z.apply ∘ framePart (p.rightBase i) ∈ V ∧
    z.apply ∘ passA (p.leftBase i) (p.rightBase i) ∈ V ∧
    z.apply ∘ passB (p.leftBase i) (p.rightBase i) ∈ V ∧
    ∀ b, z.apply ∘ p.plain i b ∈ V := by
  have two : ∀ r, readAt (reverse r) 2 = readAt r 2 := by decide
  have three : ∀ r, readAt (reverse r) 3 = readAt r 1 := by decide
  have m : p.leftBase i 1 = p.original i 3 :=
    (p.order.fixed i 1 (by decide)).trans
      (congrArg (Q.quad (p.index i true)).v (three _).symm)
  have a : p.v i true 2 = p.original i 2 :=
    congrArg (Q.quad (p.index i true)).v (two _).symm
  have b : p.v i true 1 = p.original i 3 :=
    congrArg (Q.quad (p.index i true)).v (three _).symm
  have c : p.v i true 3 = p.original i 1 :=
    congrArg (Q.quad (p.index i true)).v (reverse_one _).symm
  refine ⟨h i 0,?_,h i 2,?_⟩
  · unfold passA
    rw [p.marked i,m]
    exact h i 1
  · intro bit
    cases bit
    · change z.apply ∘ ![p.mid i,p.f.z,p.v i true 2,p.v i true 1] ∈ V
      rw [a,b]
      exact h i 3
    · change z.apply ∘ ![p.mid i,p.f.z,p.v i true 2,p.v i true 3] ∈ V
      rw [a,c]
      exact h i 4

end Plan

theorem Initial.plans (h : Initial η T W) :
    ∃ V, Tets V ∧ ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q}, Domain K →
      ∀ (f : Fan Q) (_o : Schedule Q) (z : Zoom), z.origin = f.z → Normalized η Q z →
      ∃ p : Plan Q, z.origin = p.f.z ∧ p.Sampled V z := by
  obtain ⟨V,t,c⟩ := h.centers
  refine ⟨V,t,?_⟩
  intro K F q Q d f o z oz n
  choose m hm r g using fun i => c d f z oz n (o.number (i,true)) (Plan.reverse (o.reading (i,true)))
  exact ⟨⟨f,o,m,hm,r⟩,oz,g⟩

end PolyHex.Prescribed.Unnumbered.Pairing
