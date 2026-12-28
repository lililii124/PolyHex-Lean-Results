import Gluing
import MirrorBandTemplateRest
import TileTABorder
import TilePack
import TileTAPairs
import TileTAFaces
import TileTetShapes

/-! Exact cover of the reference remainder TA, keeping 25 tetrahedra. -/
namespace PolyHex.TileCert.TA
open Set Cubical Prescribed

set_option maxRecDepth 8192

theorem positive : 0 < k := by decide

theorem full_mesh : Mesh (rest ++ temp) k := mesh positive pairs full_cert.good

theorem full_hull : support (rest ++ temp) k = hull parent k :=
  full_cert.cover positive (List.cons_ne_nil _ _) full_mesh

theorem full_eq : support (rest ++ temp) k = Tet TetPassage.v := full_hull.trans T0.parent_eq

theorem temp_eq : support temp k = TetPassage.solid false := by
  exact (cone0_cert.cover positive (List.cons_ne_nil _ _) full_mesh.right).trans T0.band_eq

theorem remainder_eq : closure (interior (Tet TetPassage.v) \ TetPassage.solid false) = support rest k :=
  (crop full_mesh pairs full_eq temp_eq).2

noncomputable def filling : TetCover 25 (closure (interior (Tet TetPassage.v) \ TetPassage.solid false)) :=
  retain full_mesh pairs full_eq temp_eq


theorem skin_exact : filling.HasSkin (traces skin k) :=
  retain_skin positive full_mesh pairs full_eq temp_eq T0.parent_eq exposed linked

#print axioms skin_exact
theorem preserve : filling.Preserve (Tet TetPassage.v) := by
  have inside : support rest k ⊆ hull parent k := by
    rw [← full_hull,support_append]
    exact subset_union_left
  have h : filling.Preserve (hull parent k) := by
    refine keep_tet (a := p0) (b := p1) (c := p2) (d := p3) (u := p5)
      skin_exact ?_ ?_ ?_ ?_ ?_ ?_
    · rw [remainder_eq]
      exact inside
    · rw [T0.remainder_eq]
      exact T0.gap1 T0.away1
    · rw [T0.remainder_eq]
      exact T0.gap2 T0.away2
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
  exact (congrArg filling.Preserve T0.parent_eq).mp h

#print axioms preserve

theorem geometric_skin : filling.HasSkin
    (tetRim false ∪
      lateral (Aperture.corner (TetPassage.entry false)) (Aperture.corner (TetPassage.exit false)) 1) := by
  have h := skin_exact
  change filling.HasSkin (traces T0.skin T0.k) at h
  rw [T0.skin,traces_append,T0.rim_eq,T0.sides_eq] at h
  exact h

theorem aligned : filling.Along (TetPassage.solid false) :=
  retain_along full_mesh pairs full_eq temp_eq (group := temp) (fun _ h => h) temp_eq

#print axioms geometric_skin
#print axioms aligned

open Turns (Point)
def coords : List Point := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15]

def convert : Gluing.Counts.Tet → Block
  | (a,b,c,d) => ⟨coords.getD a p0,coords.getD b p0,coords.getD c p0,coords.getD d p0⟩

theorem indexed : Gluing.Counts.TA.map convert = rest := rfl
theorem valid : ∀ x ∈ Gluing.Counts.TA,
    x.1 < coords.length ∧ x.2.1 < coords.length ∧
    x.2.2.1 < coords.length ∧ x.2.2.2 < coords.length := by
  have ok : Gluing.Counts.TA.all (fun (a,b,c,d) =>
      decide (a < coords.length ∧ b < coords.length ∧ c < coords.length ∧ d < coords.length)) = true := rfl
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)

theorem rational : filling.Rational :=
  retain_rational full_mesh pairs full_eq temp_eq
#print axioms indexed
#print axioms valid
#print axioms rational
#print axioms filling
end PolyHex.TileCert.TA
