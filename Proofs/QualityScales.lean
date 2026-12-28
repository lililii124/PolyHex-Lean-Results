import QualityPlan
import PairPatches

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical SJ Frame
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable {η : ℝ} {T : Set FourNodes} {W W' : Set ℝ} {z : Zoom}

/-- One change of common scale suffices at each matched edge. -/
def Linked (W W' : Set ℝ) :=
  W ⊆ W' ∧ ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a / b * c ∈ W'

theorem linked_weights (s : Scalars W) : ∃ W', Scalars W' ∧ Linked W W' := by
  obtain ⟨D,d,r⟩ := s.ratios s
  obtain ⟨E,e,m⟩ := d.products s
  exact ⟨_,s.union e,subset_union_left,fun a ha b hb c hc => Or.inr (m _ (r a ha b hb) c hc)⟩

def CappedFrame {x y : Fin 5 → X} (D : Frames x y) (W' : Set ℝ) :=
  (∀ j, D.w j ∈ W') ∧ (∀ j, D.v j ∈ W') ∧
  (∀ j, denA D.w D.v j ∈ W') ∧ (∀ j, denB D.w D.v j ∈ W')

theorem Initial.fitted (h : Initial η T W) (link : Linked W W') (p : Plan Q)
    (d : Domain K) (oz : z.origin = p.f.z) (n : Normalized η Q z) (i : Fin (F/2)) :
    ∃ D : Frames (p.leftBase i) (p.rightBase i),
      z.apply ∘ framePart (p.leftBase i) ∈ T ∧ CappedFrame D W' := by
  obtain ⟨ix,iy,_⟩ := p.pyramid_targets i d
  obtain ⟨w,l,b,hl⟩ := from_reference_pyramid _ ix (ordered_cross _ _ _) 1 one_pos
  obtain ⟨v,r,c,hr⟩ := from_reference_pyramid _ iy (ordered_cross _ _ _) 1 one_pos
  obtain ⟨bw,t⟩ := h.weights n (p.index i false) (p.order.reading (i,false)) p.f.z b
  rw [oz] at t
  have bv := (h.weights n (p.index i true) (Plan.reverse (p.order.reading (i,true))) (p.mid i) c).1
  let k := w 0 / v 0
  have kp : 0 < k := div_pos (b.positive 0) (c.positive 0)
  let u := apexWeight w 1
  let y := fun j => k * apexWeight v 1 j
  have hs := hr.rescaled k kp
  have same : u 0 = y 0 := (div_mul_cancel₀ _ (c.positive 0).ne').symm
  have a : ∀ j, 0 < denA u y j := by
    intro j
    fin_cases j
    · exact hl.weights 0
    · exact hl.weights 4
    · exact hl.weights 1
    · exact hs.weights 4
  have e : ∀ j, 0 < denB u y j := by
    intro j
    fin_cases j
    · exact hs.weights 0
    · exact hs.weights 4
    · exact hl.weights 4
    · exact hs.weights 1
  obtain ⟨f,hf⟩ := from_reference_tetra _ (p.passage_a i).1 _ a
  obtain ⟨g,hg⟩ := from_reference_tetra _ (p.passage_b i).1 _ e
  have lmem (j) : u j ∈ W' := link.1 (bw j)
  have rmem (j) : y j ∈ W' := link.2 _ (bw 0) _ (bv 0) _ (bv j)
  refine ⟨⟨l,rescale r k kp,f,g,u,y,p.marked i,same,hl,hs,hf,hg⟩,t,lmem,rmem,?_,?_⟩
  · intro j
    fin_cases j
    · exact lmem 0
    · exact lmem 4
    · exact lmem 1
    · exact rmem 4
  · intro j
    fin_cases j
    · exact rmem 0
    · exact rmem 4
    · exact lmem 4
    · exact rmem 1

end PolyHex.Prescribed.Unnumbered.Pairing
