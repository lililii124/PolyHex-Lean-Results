import PyramidPartition
import RadialPlanes
import BareSurface
import ConvexDomain
import IdentifyRegion
import Mathlib.Data.ZMod.Basic

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

abbrev Slot := Option (Fin 4)

def patch (g : Quad) (a : X) : Slot → Set X
  | none => g.body
  | some j => peak a (segment ℝ (g.v j) (g.v (j+1)))

structure Apex (Q : Grid K F q) where
  a : X
  full : ∀ f, (interior (peak a (Q.quad f).body)).Nonempty

theorem full_of_off (g : Quad) (a : X) (L : X →ₗ[ℝ] ℝ)
    (flat : ∀ x ∈ g.body, L x = L (g.v 0)) (off : L a ≠ L (g.v 0)) :
    (interior (peak a g.body)).Nonempty := by
  let v : Fin 3 → X := ![g.v 0,g.v 1,g.v 2]
  have ind : AffineIndependent ℝ v := g.three 0 1 2 (by decide) (by decide) (by decide)
  have sub (i) : v i ∈ g.body := by
    fin_cases i
    · exact (g.corners 0).1
    · exact (g.corners 1).1
    · exact (g.corners 2).1
  have away : a ∉ affineSpan ℝ (range v) := by
    intro h
    obtain ⟨s,w,hw,hp⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ X).mp h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hp
    apply off
    rw [hp,map_sum]
    simp_rw [map_smul,smul_eq_mul,show ∀ i, L (v i) = L (g.v 0) from fun i => flat _ (sub i)]
    rw [← Finset.sum_mul,hw,one_mul]
  have t : AffineIndependent ℝ (Fin.cons a v : Fin 4 → X) :=
    ConeSimplex.independent_cons_of_not_mem ind away
  have m : (interior (Tet (Fin.cons a v))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      (t.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))
  rw [PyramidFaces.tet_eq] at m
  have h : convexHull ℝ (range v) ⊆ g.body :=
    convexHull_min (range_subset_iff.mpr sub) g.convex
  exact m.mono (interior_mono (convexHull_mono (insert_subset_insert h)))

theorem choose_apex (Q : Grid K F q) : Nonempty (Apex Q) := by
  choose L nz eq using fun i => (Q.quad i).plane ((Q.quad i).corners 0).1
  obtain ⟨a,h⟩ := (PlaneCut.generic_dense L (fun i => L i ((Q.quad i).v 0)) nz).nonempty
  exact ⟨a,fun i => full_of_off _ a (L i) (eq i) (h i)⟩

theorem cover_face (g : Quad) (a : X) {S : Set X} (h : ProperFace (peak a g.body) S) :
    ∃ j, S ⊆ patch g a j := by
  have gen := PyramidFaces.generated_by_vertices h.2.2.1 h.2.2.2
  by_cases hit : a ∈ S
  · have miss : ¬ g.body ⊆ g.body ∩ S := by
      intro incl
      exact h.2.1 (Set.Subset.antisymm h.2.2.2.1
        (convexHull_min (insert_subset hit (incl.trans inter_subset_right)) h.2.2.1))
    have ex : IsExtreme ℝ g.body (g.body ∩ S) := by
      refine ⟨inter_subset_left,?_⟩
      intro x hx y hy w hw line
      obtain ⟨xs,ys⟩ := h.2.2.2.2 (peak_base _ _ hx) (peak_base _ _ hy) hw.2 line
      exact ⟨⟨hx,xs⟩,hy,ys⟩
    obtain ⟨i,sub⟩ := g.extreme_in_side (g.convex.inter h.2.2.1) ex miss
    refine ⟨some i,?_⟩
    rw [gen]
    apply convexHull_mono
    rintro x ⟨(e|base),xs⟩
    · exact Or.inl e
    · exact Or.inr (sub ⟨base,xs⟩)
  · refine ⟨none,?_⟩
    rw [gen]
    refine convexHull_min ?_ g.convex
    rintro x ⟨(e|base),xs⟩
    · exact (hit (e ▸ xs)).elim
    · exact base

namespace Apex
variable (p : Apex Q)

def cell (f) := peak p.a (Q.quad f).body
def tile (i : Fin F × Slot) := patch (Q.quad i.1) p.a i.2

theorem domain (i) : Domain (p.cell i) := by
  refine convex_domain ?_ (convex_convexHull ℝ _) (p.full i)
  rw [cell,peak,Quad.body,PyramidFaces.insert_hull]
  exact ((finite_range _).insert _).isCompact_convexHull

theorem edge (f j) : p.tile (f,some j) = peak p.a (Q.edge (Q.face_edge f j)) := by
  rw [Q.face_edge_eq]
  rfl

theorem trace (f j) : p.tile (f,some j) ∩ (Q.quad f).body = Q.edge (Q.face_edge f j) := by
  rw [p.edge,Q.face_edge_eq]
  refine Set.Subset.antisymm ?_ (subset_inter (peak_base _ _) ((Q.quad f).sides j).1)
  rintro x ⟨hx,hb⟩
  apply (Q.quad f).peak_project (p.full f) (convex_segment _ _) ((Q.quad f).sides j).1 hb
    (show (0:ℝ) < 1 from zero_lt_one)
  rw [one_smul,add_sub_cancel]
  exact hx

end Apex

end PolyHex.Prescribed.Unnumbered.PL.Winding
