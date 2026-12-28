import HexGF2
import Elimination
import Mathlib.Logic.Equiv.Fin

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open Parity Elim
local infixl:65 " ⊕₂ " => addBit
variable {F q N v : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

structure TetTable (F q N v : ℕ) where
  side : Fin q → Fin v × Fin v
  cut : Fin F → Fin v × Fin v
  corner : Fin N → Fin 4 → Fin v

namespace TetTable
variable (D : TetTable F q N v)

abbrev Row (F q N : ℕ) := Fin q ⊕ Fin F ⊕ Fin N × Fin 4 × Fin 4 × Fin 4
abbrev count (F q N : ℕ) := q + (F + N * (4 * (4 * 4)))

def index : Row F q N ≃ Fin (count F q N) :=
  let two : Fin 4 × Fin 4 ≃ Fin (4 * 4) := finProdFinEquiv
  let three := (Equiv.prodCongr (Equiv.refl (Fin 4)) two).trans finProdFinEquiv
  let tri := (Equiv.prodCongr (Equiv.refl (Fin N)) three).trans finProdFinEquiv
  let rest := (Equiv.sumCongr (Equiv.refl (Fin F)) tri).trans finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl (Fin q)) rest).trans finSumFinEquiv

def col (a b : Fin v) : Fin (v*v) := finProdFinEquiv (min a b,max a b)

theorem swap (a b : Fin v) : col a b = col b a := by
  rw [col,col,min_comm a b,max_comm a b]

def unitRow (a b : Fin v) := Boundary.point (col a b)

def lhs : Row F q N → Bits (v*v)
  | .inl j => unitRow (D.side j).1 (D.side j).2
  | .inr (.inl i) => unitRow (D.cut i).1 (D.cut i).2
  | .inr (.inr (i,a,b,c)) =>
    let r := D.corner i
    fun k => unitRow (r a) (r b) k ⊕₂ unitRow (r b) (r c) k ⊕₂ unitRow (r c) (r a) k

def mat : Mat (count F q N) (v*v) := tab fun i => tab (D.lhs (index.symm i))
def rhs : Bits (count F q N) := tab fun i => (index (F:=F) (q:=q) (N:=N) |>.symm i).isLeft

def check : Bool := (F % 2 == 0) && feasible D.mat (rhs (F:=F) (q:=q) (N:=N))

def Equations (a : Fin v → Fin v → Bool) : Prop :=
  (∀ j, a (D.side j).1 (D.side j).2 = true) ∧
  (∀ f, a (D.cut f).1 (D.cut f).2 = false) ∧
  (∀ i u w z, let r := D.corner i
              a (r u) (r w) ⊕₂ a (r w) (r z) ⊕₂ a (r z) (r u) = false)

theorem rows (p : Bits (v*v)) :
    (∀ i, dot (D.mat i) p = rhs (F:=F) (q:=q) (N:=N) i) ↔
    D.Equations (fun a b => p (col a b)) := by
  simp only [mat,rhs,tab_eq]
  constructor
  · intro all
    have h (r : Row F q N) : dot (D.lhs r) p = r.isLeft := by
      simpa only [Equiv.symm_apply_apply] using all (index r)
    refine ⟨fun j => ?_,fun f => ?_,fun i u w z => ?_⟩
    · simpa only [lhs,unitRow,TriangleSystem.dot_point] using h (.inl j)
    · simpa only [lhs,unitRow,TriangleSystem.dot_point] using h (.inr (.inl f))
    · simpa only [lhs,unitRow,TriangleSystem.dot_add,TriangleSystem.dot_point] using
        h (.inr (.inr (i,u,w,z)))
  · rintro ⟨a,b,c⟩ i
    generalize index.symm i = r
    rcases r with j|f|⟨i,u,w,z⟩
    · simpa only [lhs,unitRow,TriangleSystem.dot_point] using a j
    · simpa only [lhs,unitRow,TriangleSystem.dot_point] using b f
    · simpa only [lhs,unitRow,TriangleSystem.dot_add,TriangleSystem.dot_point] using c i u w z

theorem solvable :
    Solvable D.mat (rhs (F:=F) (q:=q) (N:=N)) ↔
    ∃ a : Fin v → Fin v → Bool, (∀ x y, a x y = a y x) ∧ D.Equations a := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_,fun x y => congrArg p (swap x y),(D.rows p).mp h⟩
  · rintro ⟨a,sym,h⟩
    let p : Bits (v*v) := fun i => a ((finProdFinEquiv (m:=v) (n:=v)).symm i).1
      ((finProdFinEquiv (m:=v) (n:=v)).symm i).2
    have eq : (fun x y => p (col x y)) = a := by
      funext x y
      simp only [col,p,Equiv.symm_apply_apply]
      rcases le_total x y with xy|yx
      · rw [min_eq_left xy,max_eq_right xy]
      · rw [min_eq_right yx,max_eq_left yx,sym]
    exact ⟨p,(D.rows p).mpr (eq.symm ▸ h)⟩

def start (b : Bool) : Fin 4 := if b then 1 else 0

def Models (t : Compatible Q diag N) : Prop :=
  ∃ tag : X → Fin v, ∃ pt : Fin v → X,
    (∀ j, D.side j = (tag (Q.edges j).1,tag (Q.edges j).2) ∧
      (pt (D.side j).1,pt (D.side j).2) = Q.edges j) ∧
    (∀ i, let g := (Q.quad i).v
          let k := start (diag i)
          D.cut i = (tag (g k),tag (g (k+2))) ∧
          (pt (D.cut i).1,pt (D.cut i).2) = (g k,g (k+2))) ∧
    (∀ i j, D.corner i j = tag (t.vertices i j) ∧ pt (D.corner i j) = t.vertices i j)

theorem solve_table {t : Compatible Q diag N} (m : D.Models t) :
    Solvable D.mat (rhs (F:=F) (q:=q) (N:=N)) ↔ ∃ φ, ClosedBits t φ := by
  obtain ⟨tag,pt,a,b,c⟩ := m
  rw [D.solvable]
  constructor
  · rintro ⟨p,sym,os,ds,ts⟩
    refine ⟨fun x y => p (tag x) (tag y),fun _ _ => sym _ _,fun j => ?_,fun f => ?_,
      fun i u w z => ?_⟩
    · simpa only [(a j).1] using os j
    · simpa only [(b f).1,start] using ds f
    · simpa only [(c i u).1,(c i w).1,(c i z).1,Around] using ts i u w z
  · rintro ⟨φ,s⟩
    refine ⟨fun x y => φ (pt x) (pt y),fun _ _ => s.symm _ _,fun j => ?_,fun f => ?_,
      fun i u w z => ?_⟩
    · exact (congrArg (fun r => φ r.1 r.2) (a j).2).trans (s.original j)
    · exact (congrArg (fun r => φ r.1 r.2) (b f).2).trans (s.diagonal f)
    · dsimp only
      rw [(c i u).2,(c i w).2,(c i z).2]
      exact s.triangle i u w z

theorem decide_given_tets {t : Compatible Q diag N} (m : D.Models t) (d : Domain K)
    (L : Lists Q B) : D.check = true ↔ ∃ C, Mesh K B C := by
  rw [check,Bool.and_eq_true,beq_iff_eq,feasible_iff,D.solve_table m,mesh_iff_gf2 t d L]

end TetTable
end PolyHex.Prescribed.Unnumbered
