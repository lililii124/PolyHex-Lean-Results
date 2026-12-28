import VertexAgreement
import HubHeights
import AffineBoundary

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ} {f g : X → ℝ}

theorem Rise.common_value (d : Domain K) (s : Surface K B) (m : Mesh K B C) (r : Rise L)
    (U V : ↥C) {x : X} (u : x ∈ U.val) (v : x ∈ V.val) : L U x = L V x :=
  Across.incident_step d s m (fun A => L U x = L A x)
    (fun A D e a b h => h.trans (r.along A D e x ⟨a,b⟩)) u v rfl

theorem Rise.panel_values (d : Domain K) (s : Surface K B) (m : Mesh K B C) (r : Rise L) :
    ∃ h, PanelHeights B h ∧ ∀ U : ↥C, ∀ x ∈ U.val, h x = L U x := by
  have value (x : X) : ∃ y : ℝ, ∀ U : ↥C, x ∈ U.val → y = L U x := by
    by_cases k : x ∈ K
    · obtain ⟨A,a,h⟩ := (m.cover _).mp k
      exact ⟨_,fun V v => r.common_value d s m ⟨A,a⟩ V h v⟩
    exact ⟨0,fun V v => (k (within m V.property v)).elim⟩
  choose h w using value
  refine ⟨h,?_,fun U x a => w x U a⟩
  intro v b
  obtain ⟨⟨A,u,face⟩,_⟩ := (m.skin _).mpr ⟨v,b,rfl⟩
  exact ⟨L ⟨A,u⟩,r.aff _,fun x hx => w x _ (face.1.2.2.2.1 hx)⟩

theorem Rise.distinct_rows (m : Mesh K B C) (r : Rise L) {U V : ↥C}
    (h : Across.Neighbors U V) : L U ≠ L V := by
  obtain ⟨x,k⟩ := m.full V.property
  have n : x ∉ U.val := fun a => Across.distinct h (Across.private_interior m k a).symm
  exact fun e => (r.strict U V h x (interior_subset k) n).ne (congrFun e x)

namespace Across
open HexSupport

/-- Two distinct facets determine a scalar affine form in space. -/
theorem two_facet_rows (m : Mesh K B C) (U : ↥C) {S T : Set X}
    (a : Facet U.val S) (b : Facet U.val T) (ne : S ≠ T)
    (u : Aff f) (v : Aff g) (es : ∀ x ∈ S, f x = g x)
    (et : ∀ x ∈ T, f x = g x) : f = g := by
  obtain ⟨x,t,n⟩ : ∃ x ∈ T, x ∉ S := by
    by_contra! h
    exact ne (b.2 _ a.1 (fun y k => h y k)).symm
  obtain ⟨H,e⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ U.property,m.convex _ U.property,m.cube _ U.property⟩
  obtain ⟨P⟩ := H.exists_planes
  obtain ⟨i,h⟩ := (H.facet_iff _).mp (by rw [e]; exact a : Facet H.body S)
  let l := fun y => P.cut i y - P.rhs i
  have w : Aff l := by
    refine ⟨(PlaneCut.linear_continuous _).sub continuous_const,?_⟩
    intro y z r s sum
    simp only [l,map_add,map_smul,smul_eq_mul]
    linarith only [congrArg (fun k => k * P.rhs i) sum]
  have p : x ∈ HexSupport.body H.corner := H.hull.subset (e.symm.subset (b.1.2.2.2.1 t))
  have pos : 0 < l x := sub_pos.mpr (lt_of_le_of_ne (P.minimal i p)
    (fun q => n (h.subset ((P.side_eq i).symm.subset ⟨p,q.symm⟩))))
  let r := fun y => l y - (f y - g y)
  have z (y) (hy : y ∈ (P.quad i).body) : l y = 0 :=
    sub_eq_zero.mpr ((P.side_eq i).subset hy).2
  have zr (y) (hy : y ∈ (P.quad i).body) : r y = 0 := by
    unfold r
    rw [z _ hy,es _ (h.subset hy),sub_self,sub_self]
  have same : r x = l x := by unfold r; rw [et x t,sub_self,sub_zero]
  obtain ⟨k,_,eq⟩ := quad_scale (P.quad i) w (w.minus (u.minus v)) z zr pos
    (show 0 < r x by rw [same]; exact pos)
  have one : k = 1 := mul_right_cancel₀ pos.ne' ((eq x).symm.trans
    (same.trans (one_mul _).symm))
  funext y
  have rel : l y - (f y - g y) = k * l y := eq y
  rw [one,one_mul] at rel
  linarith only [rel]

end Across
end PolyHex.Prescribed.Unnumbered.Lift
