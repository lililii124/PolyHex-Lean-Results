import Gluing
import MirrorBandTemplateRest
import TilePABorder
import TilePack
import TilePAPairs
import TilePAFaces
import TilePyrShapes

/-! Exact cover of the reference remainder PA, keeping 82 tetrahedra. -/
namespace PolyHex.TileCert.PA
open Set Cubical Prescribed

set_option maxRecDepth 8192

theorem positive : 0 < k := by decide

theorem full_mesh : Mesh (rest ++ temp) k := mesh positive pairs full_cert.good

theorem full_hull : support (rest ++ temp) k = hull parent k :=
  full_cert.cover positive (List.cons_ne_nil _ _) full_mesh

theorem full_eq : support (rest ++ temp) k = Turns.roof := full_hull.trans P0.parent_eq

theorem temp_eq : support temp k = (⋃ i, Turns.band false i) := by
  have m : Mesh (((cone0 ++ cone1) ++ cone2) ++ cone3) k := full_mesh.right
  rw [temp,support_append,support_append,support_append,
    cone0_cert.cover positive (List.cons_ne_nil _ _) m.left.left.left,
    cone1_cert.cover positive (List.cons_ne_nil _ _) m.left.left.right,
    cone2_cert.cover positive (List.cons_ne_nil _ _) m.left.right,
    cone3_cert.cover positive (List.cons_ne_nil _ _) m.right]
  exact P0.band_eq

theorem remainder_eq : closure (interior (Turns.roof) \ (⋃ i, Turns.band false i)) = support rest k :=
  (crop full_mesh pairs full_eq temp_eq).2

noncomputable def filling : TetCover 82 (closure (interior (Turns.roof) \ (⋃ i, Turns.band false i))) :=
  retain full_mesh pairs full_eq temp_eq


theorem skin_exact : filling.HasSkin (traces skin k) :=
  retain_skin positive full_mesh pairs full_eq temp_eq P0.parent_eq exposed linked

#print axioms skin_exact
theorem preserve : filling.Preserve (Turns.roof) := by
  have inside : support rest k ⊆ hull parent k := by
    rw [← full_hull,support_append]
    exact subset_union_left
  have h : filling.Preserve (hull parent k) := by
    refine keep_pyramid (a := p0) (b := p1) (c := p2) (d := p3) (z := p4) (u := p18)
      skin_exact ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [remainder_eq]
      exact inside
    · rw [P0.remainder_eq]
      exact P0.gap1 P0.away1
    · rw [P0.remainder_eq]
      exact P0.gap2 P0.away2
    · rw [P0.remainder_eq]
      exact P0.gap3 P0.away2
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
  exact (congrArg filling.Preserve P0.parent_eq).mp h

#print axioms preserve

theorem geometric_skin : filling.HasSkin
    (pyramidRim ∪ ⋃ i : Fin 4, lateral (Turns.layer false i.castSucc)
      (Turns.layer false i.succ) (if i = 0 then 12 else 1)) := by
  have h := skin_exact
  change filling.HasSkin (traces P0.skin P0.k) at h
  rw [P0.skin,traces_append,P0.rim_eq,P0.sides_eq] at h
  exact h

theorem aligned (j : Fin 4) : filling.Along (Turns.band false j) := by
  have m : Mesh (((cone0 ++ cone1) ++ cone2) ++ cone3) k := full_mesh.right
  rw [← P0.band_one]
  fin_cases j
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone0)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
      (cone0_cert.cover positive (List.cons_ne_nil _ _) m.left.left.left)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone1)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
      (cone1_cert.cover positive (List.cons_ne_nil _ _) m.left.left.right)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone2)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inr h))
      (cone2_cert.cover positive (List.cons_ne_nil _ _) m.left.right)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone3)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inr h)
      (cone3_cert.cover positive (List.cons_ne_nil _ _) m.right)

#print axioms geometric_skin
#print axioms aligned

open Turns (Point)
def coords : List Point := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36]

def convert : Gluing.Counts.Tet → Block
  | (a,b,c,d) => ⟨coords.getD a p0,coords.getD b p0,coords.getD c p0,coords.getD d p0⟩

theorem indexed : Gluing.Counts.PA.map convert = rest := rfl
theorem valid : ∀ x ∈ Gluing.Counts.PA,
    x.1 < coords.length ∧ x.2.1 < coords.length ∧
    x.2.2.1 < coords.length ∧ x.2.2.2 < coords.length := by
  have ok : Gluing.Counts.PA.all (fun (a,b,c,d) =>
      decide (a < coords.length ∧ b < coords.length ∧ c < coords.length ∧ d < coords.length)) = true := rfl
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)

theorem rational : filling.Rational :=
  retain_rational full_mesh pairs full_eq temp_eq
#print axioms indexed
#print axioms valid
#print axioms rational
#print axioms filling
end PolyHex.TileCert.PA
