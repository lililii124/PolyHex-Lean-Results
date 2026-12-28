import CoherentMesh
import LiftCertificate

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

variable {f g h : X → ℝ}

/-- Boundary heights whose restriction to each prescribed quadrangle is affine. -/
def PanelHeights (B : Finset Tuple) (h : X → ℝ) :=
  ∀ w ∈ B, ∃ u, Aff u ∧ ∀ x ∈ body w, h x = u x

theorem Coherent.panels (m : Mesh K B C) (r : Coherent K C h) : PanelHeights B h := by
  intro w b
  obtain ⟨⟨A,a,e⟩,_⟩ := (m.skin _).mpr ⟨w,b,rfl⟩
  obtain ⟨l,p,_,eq⟩ := r.supports A a
  exact ⟨l,p,fun x hx => (eq.symm.subset (e.1.2.2.2.1 hx)).2⟩

theorem Aff.minus (u : Aff f) (v : Aff g) : Aff (fun x => f x - g x) := by
  refine ⟨u.1.sub v.1,fun x y a b sum => ?_⟩
  dsimp only
  rw [u.2 _ _ _ _ sum,v.2 _ _ _ _ sum]
  ring

theorem Coherent.normalize (r : Coherent K C h) (u : Aff f)
    (onSkin : ∀ x ∈ frontier K, h x = f x) : RegularLift K C (fun x => h x - f x) := by
  refine ⟨r.cont.sub u.1.continuousOn,⟨r.convex.1,?_⟩,fun x hx => sub_eq_zero.mpr (onSkin x hx),?_⟩
  · intro x hx y hy a b ha hb sum
    have le : h (a • x + b • y) ≤ a * h x + b * h y := r.convex.2 hx hy ha hb sum
    change h _ - f _ ≤ a * (h x - f x) + b * (h y - f y)
    rw [u.2 _ _ _ _ sum]
    linarith only [le]
  · intro A a
    obtain ⟨l,p,s,e⟩ := r.supports A a
    refine ⟨_,p.minus u,fun x hx => sub_le_sub_right (s x hx) _,?_⟩
    rw [← e]
    ext x
    exact and_congr_right fun _ => sub_left_inj

theorem Aff.agree_hull (u : Aff f) (v : Aff g) {S : Set X}
    (e : ∀ x ∈ S, f x = g x) : ∀ x ∈ convexHull ℝ S, f x = g x := by
  have c : Convex ℝ {x | f x = g x} := by
    intro x hx y hy a b _ _ sum
    change f _ = g _
    rw [u.2 _ _ _ _ sum,v.2 _ _ _ _ sum,show f x = g x from hx,show f y = g y from hy]
  exact fun _ hx => convexHull_min (fun x h => e x h) c hx

theorem Aff.through_four (u : Aff f) (v : Aff g) {w : Fin 4 → X}
    (ind : AffineIndependent ℝ w) (e : ∀ j, f (w j) = g (w j)) : f = g := by
  have span := ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin])
  have onHull := u.agree_hull v (S := range w) (by rintro _ ⟨j,rfl⟩; exact e j)
  funext x
  have h : x ∈ affineSpan ℝ (range w) := by rw [span]; trivial
  obtain ⟨y,hy,t,ht,a⟩ := ConeSimplex.span_witness h
  have q := onHull _ a
  have sum : 1-t+t = 1 := sub_add_cancel _ _
  rw [u.2 _ _ _ _ sum,v.2 _ _ _ _ sum,onHull y hy] at q
  exact mul_left_cancel₀ (sub_pos.mpr ht.2).ne' (add_right_cancel q)

theorem Aff.across (u : Aff f) (v : Aff g) {x y z w o : X}
    (p : o ∈ openSegment ℝ x y) (q : o ∈ openSegment ℝ z w)
    (a : f x = g x) (b : f y = g y) (c : f z = g z) : f w = g w := by
  have mid : f o = g o := by
    obtain ⟨i,j,_,_,sum,rfl⟩ := p
    rw [u.2 _ _ _ _ sum,v.2 _ _ _ _ sum,a,b]
  obtain ⟨i,j,_,hj,sum,rfl⟩ := q
  rw [u.2 _ _ _ _ sum,v.2 _ _ _ _ sum,c] at mid
  exact mul_left_cancel₀ hj.ne' (add_left_cancel mid)

end PolyHex.Prescribed.Unnumbered.Lift
