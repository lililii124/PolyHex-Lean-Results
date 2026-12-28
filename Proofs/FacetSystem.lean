import FacetSupports

namespace PolyHex.Prescribed.Unnumbered.Lift.View
open Set Cubical

variable {P : Set X} {Q : Set Y} {B : Finset Tuple}

theorem intersection (q : Poly4 Q) (z : Y)
    (h : ∀ S, Facet4 Q S → ∃ a : Plane, a.Valid Q ∧ S = a.face Q ∧ 0 ≤ a.gap z) :
    z ∈ Q := by
  by_contra bad
  obtain ⟨o,ho⟩ := q.1
  obtain ⟨y,hy,r,s,p,t,e,rfl⟩ := near q.2.1.isClosed.isOpen_compl bad o
  let y := r • z + s • o
  have hy' : y ∉ Q := hy
  have line := convex_segment (𝕜:=ℝ) o y
  have sub : segment ℝ o y ⊆ interior Q ∪ Qᶜ := by
    intro x hx
    by_cases m : x ∈ Q
    · left
      by_contra no
      obtain ⟨S,f,g⟩ := covered q (show x ∈ frontier Q from ⟨subset_closure m,no⟩)
      obtain ⟨a,v,u,k⟩ := h S f
      have endpos : 0 < a.gap y := by
        unfold y
        rw [a.mix _ _ _ _ e]
        exact add_pos_of_nonneg_of_pos (mul_nonneg p.le k) (mul_pos t (v.2 o ho))
      rw [u] at g
      obtain ⟨l,b,c,d,w,rfl⟩ := hx
      have zero := g.2
      rw [a.mix _ _ _ _ w] at zero
      rcases c.eq_or_lt with eq|pos
      · rw [← eq,show b = 1 by linarith,zero_mul,one_mul,zero_add] at zero
        exact endpos.ne' zero
      exact (add_pos_of_pos_of_nonneg (mul_pos pos (v.2 o ho)) (mul_nonneg d endpos.le)).ne' zero
    exact Or.inr m
  have sub' := line.isPreconnected.subset_left_of_subset_union isOpen_interior
    q.2.1.isClosed.isOpen_compl (disjoint_left.mpr (fun _ a b => b (interior_subset a)))
    sub ⟨o,left_mem_segment ℝ o y,ho⟩
  exact hy' (interior_subset (sub' (right_mem_segment ℝ o y)))

abbrev Side (P : Set X) (Q : Set Y) := {S : Set Y // Facet4 Q S ∧ S ≠ top P}

structure Diagram (P : Set X) (B : Finset Tuple) (Q : Set Y) where
  input : Admissible P B
  poly : Almost P Q
  roof : Plane
  main : roof.Valid Q
  eq : top P = roof.face Q
  cut : Side P Q → Plane
  valid : ∀ i, (cut i).Valid Q
  same : ∀ i, i.val = (cut i).face Q

theorem diagram (d : Admissible P B) (q : Almost P Q) : Nonempty (Diagram P B Q) := by
  obtain ⟨u,v,e⟩ := supporting q.1 q.2.1
  choose a b c using fun i : Side P Q => supporting q.1 i.property.1
  exact ⟨⟨d,q,u,v,e,a,b,c⟩⟩

namespace Diagram
variable (D : Diagram P B Q)

include D in
theorem sides_finite : Finite (Side P Q) := by
  have fin : {S | Facet4 Q S ∧ S ≠ top P}.Finite :=
    (View.finite D.poly.1).subset (fun _ s => s.1.1)
  exact fin.to_subtype

theorem mem (z : Y) : z ∈ Q ↔ 0 ≤ D.roof.gap z ∧ ∀ i, 0 ≤ (D.cut i).gap z := by
  refine ⟨fun h => ⟨D.main.1 z h,fun i => (D.valid i).1 z h⟩,fun h => intersection D.poly.1 z ?_⟩
  intro S f
  by_cases e : S = top P
  · exact ⟨_,D.main,e.trans D.eq,h.1⟩
  let i : Side P Q := ⟨S,f,e⟩
  exact ⟨_,D.valid i,D.same i,h.2 i⟩

end Diagram
end PolyHex.Prescribed.Unnumbered.Lift.View
