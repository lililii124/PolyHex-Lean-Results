import BeltCrossing

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Layout
variable (D : Layout K B)

theorem support (p) :
    ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ K, d ≤ L x) ∧
      ∀ x ∈ K, L x = d ↔ x ∈ body (D.face p) := by
  obtain ⟨g,b⟩ := D.quad p
  have f : Facet K g.body := by
    have m := D.fac p
    rw [← b] at m
    exact m
  obtain ⟨z,s,t⟩ := g.diagonals
  have gz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 s
  have zk := f.1.2.2.2.1 gz
  have out : z ∉ interior K :=
    fun i => f.1.2.1 (FacetGeometry.extreme_interior f.1.2.2.2 i gz)
  have cv := D.input.2.2.1
  obtain ⟨F,h⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior out
  have weak : K ⊆ {x | F x ≤ F z} :=
    D.input.1.solid.symm.subset.trans (closure_minimal (fun x hx => (h _ hx).le)
      (isClosed_le F.continuous continuous_const))
  let S := F.toExposed K
  have ex : IsExposed ℝ K S := ContinuousLinearMap.toExposed.isExposed
  have hit : z ∈ S := ⟨zk,fun _ a => weak a⟩
  have ne : S ≠ K := by
    intro e
    obtain ⟨x,hx⟩ := interior_point D.input.1
    exact (h x hx).not_le ((show x ∈ S from e.symm.subset (interior_subset hx)).2 z zk)
  have contain : g.body ⊆ S := by
    have r : IsExtreme ℝ g.body (g.body ∩ S) :=
      (f.1.2.2.2.inter ex.isExtreme).mono f.1.2.2.2.1 inter_subset_left
    exact (g.center_forces r (g.convex.inter (ex.convex cv)) ⟨gz,hit⟩ s t).trans inter_subset_right
  have equal := f.2 S ⟨⟨z,hit⟩,ne,ex.convex cv,ex.isExtreme⟩ contain
  refine ⟨-F.toLinearMap,-F z,fun x hx => neg_le_neg (weak hx),fun x hx => ?_⟩
  rw [← b]
  change -F x = -F z ↔ x ∈ g.body
  rw [equal,neg_inj]
  exact ⟨fun e => ⟨hx,fun y hy => (show F y ≤ F z from weak hy).trans_eq e.symm⟩,
    fun a => le_antisymm (weak hx) (a.2 z zk)⟩

theorem certificate (i : Fin 2) (L : X →ₗ[ℝ] ℝ) (d : ℝ)
    (eq : ∀ j, L (D.v (mid j)) = d) (up : ∀ j, d < L (D.v (tip i j))) :
    ∃ P : HexSupport.Planes (D.block i), P.cut 5 = L ∧ P.rhs 5 = d ∧
      ∀ f, f ≠ 5 → ∀ x ∈ K, P.rhs f ≤ P.cut f x := by
  choose H b le flat using D.support
  let F := fun f => if f = (5 : Fin 6) then L else H (address i f)
  let c := fun f => if f = (5 : Fin 6) then d else b (address i f)
  have row (f) (u) (ne : f ≠ 5) :
      F f (D.block i u) = c f ↔ HexSupport.On f u := by
    simp only [F,c,if_neg ne]
    exact (flat _ _ (D.vertex (node i u)).1).trans
      ((D.member (address i f) _).trans (slot _ _ ne _))
  have bounds (f) (ne : f ≠ 5) (x) (hx : x ∈ K) : c f ≤ F f x := by
    simp only [F,c,if_neg ne]
    exact le _ _ hx
  refine ⟨⟨F,c,?_,?_⟩,by simp [F],by simp [c],bounds⟩
  · intro f u h
    by_cases a : f = 5
    · subst f
      have onFace := (top_row u).mp h
      simp only [F,c,if_true,block,Function.comp_apply,node,onFace]
      exact eq _
    exact (row f u a).mpr h
  · intro f u h
    by_cases a : f = 5
    · subst f
      have miss := mt (top_row u).mpr h
      simp only [F,c,if_true,block,Function.comp_apply,node,if_neg miss]
      exact up _
    exact lt_of_le_of_ne (bounds f a _ (D.vertex (node i u)).1)
      (fun e => h ((row f u a).mp e.symm))

theorem section_eq (i : Fin 2) (L : X →ₗ[ℝ] ℝ) (d : ℝ)
    (eq : ∀ j, L (D.v (mid j)) = d) (up : ∀ j, d < L (D.v (tip i j))) :
    Nonempty (HexSupport.Planes (D.block i)) ∧
    D.region i = K ∩ {x | d ≤ L x} ∧ D.waist = D.region i ∩ {x | L x = d} := by
  obtain ⟨P,f,g,r⟩ := D.certificate i L d eq up
  refine ⟨⟨P⟩,Subset.antisymm ?_ ?_,?_⟩
  · have inc : range (D.block i) ⊆ K := by
      rintro _ ⟨u,rfl⟩
      exact (D.vertex _).1
    intro x hx
    have cut := P.minimal 5 hx
    rw [f,g] at cut
    exact ⟨convexHull_min inc D.input.2.2.1 hx,cut⟩
  · rintro x ⟨hx,h⟩
    by_contra miss
    obtain ⟨j,lt⟩ := Across.missing P miss
    by_cases t : j = 5
    · rw [t,f,g] at lt
      exact lt.not_le h
    exact lt.not_le (r j t x hx)
  · have e := P.side_eq 5
    rw [f,g,D.bottom] at e
    exact e

end Layout

end PolyHex.Prescribed.Unnumbered.Lift.Belt
