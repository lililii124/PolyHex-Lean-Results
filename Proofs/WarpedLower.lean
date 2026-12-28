import FourPanels
import WarpedExample

namespace PolyHex.Prescribed.Unnumbered.Incidences
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

def fan (j : Fin 4) (i : Fin 4) : Panel :=
  .inr (if i.val < 2 then 0 else 1,if i.val % 2 = 0 then j else j-1)

theorem fan_injective : ∀ j i k, fan j i = fan j k → i = k := by decide

theorem fan_corner : ∀ j i, ∃ k, panelVertex (fan j i) k = (1,j) := by decide

theorem ring_two (s : Surface K B) (m : Mesh K B C) {v : RingVertex → X}
    (p : PanelList B v) (j : Fin 4) :
    ∃ A ∈ C, ∃ D ∈ C, A ≠ D ∧ v (1,j) ∈ A ∩ D := by
  obtain ⟨inj,r,f⟩ := p
  apply two_at s m (panelTuple v r ∘ fan j)
    (fun i => (f _).mpr ⟨_,rfl⟩) ((panel_injective inj r).comp (fun _ _ => fan_injective j _ _))
  intro i
  obtain ⟨k,h⟩ := fan_corner j i
  obtain ⟨u,e⟩ := reading_onto (r (fan j i)) k
  exact ⟨u,congrArg v ((congrArg (panelVertex (fan j i)) e).trans h)⟩

theorem small_shared (s : Surface K B) (m : Mesh K B C) {v : RingVertex → X}
    (p : PanelList B v) (n : C.card ≤ 2) : ¬ AffineIndependent ℝ (fun j : Fin 4 => v (1,j)) := by
  classical
  intro independent
  obtain ⟨A,a,D,d,ne,_⟩ := ring_two s m p 0
  let u := fun j : Fin 4 => v (1,j)
  have all (H) (b : H ∈ C) (j) : u j ∈ H := by
    obtain ⟨U,h,V,k,q,mx⟩ := ring_two s m p j
    have e : ({U,V} : Finset (Set X)) = C := by
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨h,k⟩
      · rw [Finset.card_pair q]
        exact n
    have c : H ∈ ({U,V} : Finset (Set X)) := by rw [e]; exact b
    rcases Finset.mem_insert.mp c with rfl|r
    · exact mx.1
    rw [Finset.mem_singleton.mp r]
    exact mx.2
  have sub : convexHull ℝ (range u) ⊆ A ∩ D := by
    apply convexHull_min _ ((m.convex _ a).inter (m.convex _ d))
    rintro _ ⟨j,rfl⟩
    exact ⟨all A a j,all D d j⟩
  have full : (interior (convexHull ℝ (range u))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      (independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))
  obtain ⟨x,hx⟩ := full
  have i : x ∈ interior A := interior_mono (sub.trans inter_subset_left) hx
  have eq : (⟨A,a⟩ : ↥C) = ⟨D,d⟩ := Lift.Across.private_interior m i (sub (interior_subset hx)).2
  exact ne (congrArg Subtype.val eq)

/-- This bound applies to arbitrary conforming fills, with no lifting,
    convexity of the whole region or rationality hypothesis. -/
theorem warped_lower (s : Surface K B) (p : WarpedBicuboid B) (m : Mesh K B C) :
    5 ≤ C.card := by
  obtain ⟨v,b,h⟩ := p
  exact (gap s ⟨v,b⟩ m).resolve_left fun n => small_shared s m b n h

theorem warped_example_lower (m : Mesh Warp.solid Warp.skin C) : 5 ≤ C.card :=
  warped_lower Warp.surface Warp.warped m

end PolyHex.Prescribed.Unnumbered.Incidences
