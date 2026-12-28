import SchlegelLift

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

/-- Exact supporting planes on the given cells. Boundary heights are free. -/
structure Coherent (K : Set X) (C : Finset (Set X)) (h : X → ℝ) : Prop where
  cont : ContinuousOn h K
  convex : ConvexOn ℝ K h
  supports : ∀ A ∈ C, ∃ l, Aff l ∧ (∀ x ∈ K, l x ≤ h x) ∧ equalizer K h l = A

theorem RegularLift.coherent (r : RegularLift K C h) : Coherent K C h :=
  ⟨r.cont,r.convex,r.supports⟩

namespace Coherent

theorem lower (d : Domain K) (r : Coherent K C h) :
    ∃ g, Coherent K C g ∧ ∀ x ∈ K, g x < 0 := by
  obtain ⟨z,_,maxi⟩ := d.compact.exists_isMaxOn d.connected.nonempty r.cont
  let t := h z + 1
  refine ⟨fun x => h x - t,⟨r.cont.sub continuousOn_const,⟨r.convex.1,?_⟩,?_⟩,?_⟩
  · intro x hx y hy a b ha hb sum
    have le : h (a • x + b • y) ≤ a * h x + b * h y := r.convex.2 hx hy ha hb sum
    change h _ - t ≤ a * (h x - t) + b * (h y - t)
    linarith only [le,congrArg (fun k => k * t) sum]
  · intro A a
    obtain ⟨l,f,s,e⟩ := r.supports A a
    refine ⟨fun x => l x - t,⟨f.1.sub continuous_const,?_⟩,fun x hx => sub_le_sub_right (s x hx) _,?_⟩
    · intro x y a b sum
      dsimp only
      rw [f.2 _ _ _ _ sum]
      linarith only [congrArg (fun k => k * t) sum]
    · rw [← e]
      ext x
      exact and_congr_right fun _ => sub_left_inj
  · intro x hx
    exact sub_neg.mpr (lt_of_le_of_lt (maxi hx) (lt_add_one _))

end Coherent
end PolyHex.Prescribed.Unnumbered.Lift
