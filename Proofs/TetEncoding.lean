import DecideHex
import SphereCubification
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open TetTable
variable {F q N : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem table_exists (t : Compatible Q diag N) :
    ∃ v, ∃ D : TetTable F q N v, D.Models t := by
  classical
  let V := range (fun a : Fin q => (Q.edges a).1) ∪ range (fun a : Fin q => (Q.edges a).2) ∪
    range (fun a : Fin F × Fin 4 => (Q.quad a.1).v a.2) ∪
    range (fun a : Fin N × Fin 4 => t.vertices a.1 a.2)
  have hV : V.Finite := (((finite_range _).union (finite_range _)).union (finite_range _)).union
    (finite_range _)
  letI : Fintype V := hV.fintype
  let e := Fintype.equivFin V
  let tag : X → Fin (Fintype.card V + 1) := fun x => if h : x ∈ V then (e ⟨x,h⟩).succ else 0
  let pt : Fin (Fintype.card V + 1) → X := Fin.cases 0 (fun j => (e.symm j).val)
  have code {x} (h : x ∈ V) : pt (tag x) = x := by
    simp only [tag,dif_pos h,pt,Fin.cases_succ,Equiv.symm_apply_apply]
  let D : TetTable F q N (Fintype.card V + 1) :=
    { side := fun j => (tag (Q.edges j).1,tag (Q.edges j).2)
      cut := fun f => (tag ((Q.quad f).v (start (diag f))),tag ((Q.quad f).v (start (diag f)+2)))
      corner := fun i j => tag (t.vertices i j) }
  refine ⟨_,D,tag,pt,fun j => ⟨rfl,?_⟩,fun f => ⟨rfl,?_⟩,fun i j => ⟨rfl,?_⟩⟩
  · exact Prod.ext (code (Or.inl (Or.inl (Or.inl ⟨j,rfl⟩))))
      (code (Or.inl (Or.inl (Or.inr ⟨j,rfl⟩))))
  · exact Prod.ext (code (Or.inl (Or.inr ⟨(f,start (diag f)),rfl⟩)))
      (code (Or.inl (Or.inr ⟨(f,start (diag f)+2),rfl⟩)))
  · exact code (Or.inr ⟨(i,j),rfl⟩)

theorem coded_cube : ∃ w K B, Represents w K B ∧ w.nf = 6 ∧ ∃ C, Mesh K B C := by
  obtain ⟨B,⟨s,e,small⟩,rat,card⟩ := cube40_example
  obtain ⟨w,h⟩ := encode_rational CubeExample.domain s rat
  obtain ⟨C,m,_⟩ := cube40_uniform B s e small
  exact ⟨w,_,_,h,h.spec.2.symm.trans card,C,m⟩

theorem table_test_cube :
    ∃ v, ∃ D : TetTable 6 12 12 v, D.check = true ∧
      ∃ t : Compatible CubeExample.grid (fun _ => false) 12, D.Models t := by
  obtain ⟨t,_⟩ := start_convex CubeExample.domain CubeExample.cube_convex CubeExample.grid
    (fun _ => false)
  obtain ⟨v,D,h⟩ := table_exists t
  obtain ⟨B,L⟩ := lists_exist CubeExample.grid
  obtain ⟨C,m,_⟩ := cube40_uniform B L.surface (by rw [L.card]) (by rw [L.card]; decide)
  exact ⟨v,D,(D.decide_given_tets h CubeExample.domain L).mpr ⟨C,m⟩,t,h⟩

def checkRadial (w : HexInput) : Bool := w.nf % 2 == 0

/-- A boundary-only executable decision on the promised visibility class. -/
theorem checkRadial_iff {w} (a : Represents w K B) (k : HasKernel K) :
    checkRadial w = true ↔ ∃ C, Mesh K B C := by
  rw [checkRadial,beq_iff_eq,← a.spec.2]
  constructor
  · intro even
    obtain ⟨C,m,_⟩ := kernel_even_bound a.1 a.2.1 k even
    exact ⟨C,m⟩
  · exact fun h => ((mesh_iff_cycles a.1 a.2.1).mp h).1
end PolyHex.Prescribed.Unnumbered
