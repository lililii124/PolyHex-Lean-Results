import SchlegelLift

namespace PolyHex.Prescribed.Unnumbered.Lift.View
open Set Cubical
variable {A B : Set Y} {u v : Y → Y}

/-- This only asks for betweenness in the source, not in its affine span. -/
structure Straight (A B : Set Y) (u : Y → Y) : Prop where
  cv : Convex ℝ A
  maps : MapsTo u A B
  line : ∀ {x}, x ∈ A → ∀ {y}, y ∈ A → ∀ {z}, z ∈ openSegment ℝ x y →
    u z ∈ openSegment ℝ (u x) (u y)

namespace Straight

def pull (e : Straight A B u) (S : Poset4 B) : Poset4 A :=
  ⟨A ∩ u ⁻¹' S.val,by
    refine ⟨convex_iff_openSegment_subset.mpr ?_,inter_subset_left,?_⟩
    · intro x hx y hy z h
      exact ⟨e.cv.openSegment_subset hx.1 hy.1 h,
        S.property.1.openSegment_subset hx.2 hy.2 (e.line hx.1 hy.1 h)⟩
    · intro x hx y hy z hz h
      obtain ⟨p,q⟩ := S.property.2.2 (e.maps hx) (e.maps hy) hz.2 (e.line hx hy h)
      exact ⟨⟨hx,p⟩,⟨hy,q⟩⟩⟩

theorem undo (e : Straight A B u) (f : Straight B A v)
    (h : ∀ x ∈ A, v (u x) = x) (S : Poset4 A) : e.pull (f.pull S) = S := by
  apply Subtype.ext
  ext x
  change x ∈ A ∧ u x ∈ B ∧ v (u x) ∈ S.val ↔ x ∈ S.val
  constructor
  · rintro ⟨p,_,q⟩
    exact h x p ▸ q
  · intro p
    have a := S.property.2.1 p
    exact ⟨a,e.maps a,(h x a).symm ▸ p⟩

def iso (e : Straight A B u) (f : Straight B A v)
    (h : ∀ x ∈ A, v (u x) = x) (k : ∀ x ∈ B, u (v x) = x) : Poset4 A ≃o Poset4 B where
  toFun := f.pull
  invFun := e.pull
  left_inv := e.undo f h
  right_inv := f.undo e k
  map_rel_iff' := by
    intro S T
    change B ∩ v ⁻¹' S.val ⊆ B ∩ v ⁻¹' T.val ↔ S.val ⊆ T.val
    constructor
    · intro sub x a
      have p := S.property.2.1 a
      have m := sub (show u x ∈ B ∩ v ⁻¹' S.val from ⟨e.maps p,show v (u x) ∈ S.val from (h x p).symm ▸ a⟩)
      exact (show v (u x) ∈ T.val from m.2) |> fun r => h x p ▸ r
    · exact fun sub _ a => ⟨a.1,sub a.2⟩

end Straight
end PolyHex.Prescribed.Unnumbered.Lift.View
