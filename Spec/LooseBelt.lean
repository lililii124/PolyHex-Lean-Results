import BeltHeights

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

structure Strip (K : Set X) (B : Finset Tuple) where
  surf : Surface K B
  v : RingVertex → X
  r : Panel → Reading
  faces : ∀ w, w ∈ B ↔ ∃ p, panelTuple v r p = w
  warp : AffineIndependent ℝ (v ∘ mid)

namespace Strip
variable (D : Strip K B) {h : X → ℝ}

def face (p : Panel) : Tuple := panelTuple D.v D.r p

theorem listed (p) : D.face p ∈ B := (D.faces _).mpr ⟨p,rfl⟩

theorem quad (p) : ∃ g : Quad, g.v = D.face p :=
  (D.surf.strict _ (D.listed p)).exists_quad

theorem locate (p) (j) : ∃ k, D.face p k = D.v (panelVertex p j) := by
  obtain ⟨k,e⟩ := reading_onto (D.r p) j
  exact ⟨k,by rw [← e]; rfl⟩

theorem diag (p) : ∃ z, ∀ j, z ∈ openSegment ℝ
    (D.v (panelVertex p j)) (D.v (panelVertex p (j+2))) := by
  obtain ⟨g,e⟩ := D.quad p
  obtain ⟨z,a,b⟩ := g.diagonals
  have pair (i : Fin 4) : z ∈ openSegment ℝ (g.v i) (g.v (i+2)) := by
    fin_cases i
    · exact a
    · exact b
    · rw [openSegment_symm]; exact a
    · rw [openSegment_symm]; exact b
  refine ⟨z,fun j => ?_⟩
  obtain ⟨k,u⟩ := reading_onto (D.r p) j
  have h := pair k
  rw [e] at h
  change z ∈ openSegment ℝ (D.v (panelVertex p (readAt (D.r p) k)))
    (D.v (panelVertex p (readAt (D.r p) (k+2)))) at h
  rwa [rotate _ _ _ u,u] at h

theorem incident_height (ph : PanelHeights B h) (p) :
    ∃ f, Aff f ∧ ∀ j, h (D.v (panelVertex p j)) = f (D.v (panelVertex p j)) := by
  obtain ⟨f,a,b⟩ := ph _ (D.listed p)
  exact ⟨f,a,fun j => b _ (subset_convexHull ℝ _ (D.locate p j))⟩

/-- Propagation over a quadrangular belt uses both open diagonals.
    The function is fixed on the end and at one vertex of the waist. -/
theorem propagate (ph : PanelHeights B h) (i) {f : X → ℝ} (u : Aff f)
    (endFace : ∀ j, h (D.v (tip i j)) = f (D.v (tip i j)))
    (t : Fin 4) (seed : h (D.v (mid t)) = f (D.v (mid t))) :
    ∀ j, h (D.v (mid j)) = f (D.v (mid j)) := by
  have step (j) (base : h (D.v (mid j)) = f (D.v (mid j))) :
      h (D.v (mid (j+1))) = f (D.v (mid (j+1))) := by
    obtain ⟨k,t,a,b,c,d⟩ := partner i j
    obtain ⟨g,v,e⟩ := D.incident_height ph (.inr (i,j))
    obtain ⟨_,p⟩ := D.diag (.inr (i,j))
    have m := p k
    have n := p t
    rw [a,b] at m
    rw [c,d] at n
    have r := e k
    have s := e (k+2)
    have q := e t
    have w := e (t+2)
    rw [a] at r
    rw [b] at s
    rw [c] at q
    rw [d] at w
    exact s.trans (v.across u n m (q.symm.trans (endFace _))
      (w.symm.trans base) (r.symm.trans (endFace _)))
  have one := step t seed
  have two := step _ one
  have three := step _ two
  intro j
  rcases (by decide : ∀ j t : Fin 4, j = t ∨ j = t+1 ∨ j = t+1+1 ∨ j = t+1+1+1) j t with
    rfl|rfl|rfl|rfl
  · exact seed
  · exact one
  · exact two
  · exact three

end Strip
end PolyHex.Prescribed.Unnumbered.Lift.Belt
