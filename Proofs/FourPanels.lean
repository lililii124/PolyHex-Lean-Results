import CellIncidences
import HingeNeighbor

namespace PolyHex.Prescribed.Unnumbered.Incidences
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

theorem body_unique (s : Surface K B) {u v : Tuple} (a : u ∈ B) (b : v ∈ B)
    (e : body u = body v) : u = v := by
  by_contra diff
  have k := s.meet _ a _ b diff
  rw [← e,inter_self] at k
  obtain ⟨g,rfl⟩ := (s.strict _ a).exists_quad
  exact ((contact_iff g g.convex).mp k).2 Subset.rfl

theorem too_many (s : Surface K B) (m : Mesh K B C) {x : X}
    (p : Fin 4 → Tuple) (b : ∀ i, p i ∈ B) (inj : Function.Injective p)
    (hit : ∀ i, x ∈ range (p i)) {A} (a : A ∈ C) (all : ∀ i, Facet A (body (p i))) :
    False := by
  classical
  obtain ⟨H,rfl⟩ := (hexCell_iff_unitCube _).mpr ⟨m.compact _ a,m.convex _ a,m.cube _ a⟩
  have corner : x ∈ H.body.extremePoints ℝ := by
    apply (all 0).1.2.2.2.extremePoints_subset_extremePoints
    obtain ⟨g,e⟩ := (s.strict _ (b 0)).exists_quad
    have h := hit 0
    rw [← e] at h ⊢
    obtain ⟨k,rfl⟩ := h
    exact g.corners k
  rw [H.vertices] at corner
  obtain ⟨u,rfl⟩ := corner
  obtain ⟨P⟩ := H.exists_planes
  choose j eq using fun i => (H.facet_iff _).mp (all i)
  have hf (i) : HexSupport.On (j i) u := by
    apply (P.side_iff (j i) u).mp
    rw [eq i]
    exact subset_convexHull _ _ (hit i)
  let F := Finset.univ.filter (fun f => HexSupport.On f u)
  have n : F.card = 3 :=
    (by decide : ∀ u : Corner, (Finset.univ.filter (fun f => HexSupport.On f u)).card = 3) u
  let t : Fin 4 → ↥F := fun i => ⟨j i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf i⟩⟩
  have one : Function.Injective t := by
    intro i k e
    have same : j i = j k := congrArg Subtype.val e
    exact inj (body_unique s (b i) (b k)
      ((eq i).symm.trans ((congrArg (HexSupport.sideBody H.corner) same).trans (eq k))))
  have le := Fintype.card_le_of_injective t one
  rw [Fintype.card_fin,Fintype.card_coe,n] at le
  omega

theorem two_at (s : Surface K B) (m : Mesh K B C) {x : X}
    (p : Fin 4 → Tuple) (b : ∀ i, p i ∈ B) (inj : Function.Injective p)
    (hit : ∀ i, x ∈ range (p i)) :
    ∃ A ∈ C, ∃ D ∈ C, A ≠ D ∧ x ∈ A ∩ D := by
  have own (i) : ∃ A ∈ C, Facet A (body (p i)) := ((m.skin _).mpr ⟨_,b i,rfl⟩).1
  choose A a f using own
  have member (i) : x ∈ A i := (f i).1.2.2.2.1 (subset_convexHull _ _ (hit i))
  by_cases step : ∃ i, A 0 ≠ A i
  · obtain ⟨i,k⟩ := step
    exact ⟨_,a 0,_,a i,k,member 0,member i⟩
  apply (too_many s m p b inj hit (a 0) ?_).elim
  intro i
  have e : A 0 = A i := by_contra fun n => step ⟨i,n⟩
  rw [e]
  exact f i

end PolyHex.Prescribed.Unnumbered.Incidences
