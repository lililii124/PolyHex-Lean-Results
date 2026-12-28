import InputWalls
import Mathlib.Data.List.Dedup

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Cubical Set

def cuts (F : ℕ) : List (CutGrid.Index F) :=
  (List.finRange F).flatMap fun i => [false,true].flatMap fun b =>
    (List.finRange 4).map fun j => ((i,b),j)

theorem present {F : ℕ} (k : CutGrid.Index F) : k ∈ cuts F := by
  rcases k with ⟨⟨i,b⟩,j⟩
  cases b <;> simp [cuts]

theorem cuts_count (F : ℕ) : (cuts F).length = 8 * F := by
  have count (L : List (Fin F)) : (L.flatMap fun i => [false,true].flatMap fun b =>
      (List.finRange 4).map fun j => ((i,b),j)).length = 8 * L.length := by
    induction L with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp
      omega
  rw [cuts,count,List.length_finRange]

def layer {I : Type} (L : List I) (g : I → List Point) := (L.flatMap g).dedup

theorem in_layer {I : Type} {L : List I} {g : I → List Point} {i x}
    (h : i ∈ L) (e : x ∈ g i) : x ∈ layer L g :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨i,h,e⟩)

theorem layer_bound {I : Type} (L : List I) (g : I → List Point) {b : ℕ}
    (h : ∀ i, (g i).length ≤ b) : (layer L g).length ≤ L.length * b := by
  apply (List.dedup_sublist _).length_le.trans
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h i)

/-- Enumerate intersections of triples, discarding repeated coordinates
at each level. Dependent triples can contribute a harmless extra point. -/
def candidates (w : HexInput) :=
  let D := cuts w.nf
  layer D fun i => layer D fun j => layer D fun k =>
    [Wall.solve (wall w i) (wall w j) (wall w k)]

theorem candidate_count (w : HexInput) :
    (candidates w).length ≤ (8*w.nf)^3 := by
  let D := cuts w.nf
  have eq : (8*w.nf)^3 = D.length * (D.length * (D.length * 1)) := by
    dsimp [D]
    rw [cuts_count]
    ring
  rw [eq]
  exact layer_bound D _ (fun _ => layer_bound D _ (fun _ => layer_bound D _ (fun _ => le_rfl)))

theorem candidate (w : HexInput) (i j k) :
    Wall.solve (wall w i) (wall w j) (wall w k) ∈ candidates w :=
  in_layer (present i) (in_layer (present j) (in_layer (present k) (List.mem_singleton.mpr rfl)))

theorem Names.extreme {K : Set X} {F q : ℕ} {Q : Grid K F q} {w : HexInput}
    (N : Names Q w) {s} {x : X} (e : x ∈ (N.planes.Region s).extremePoints ℝ) :
    ∃ p ∈ candidates w, cast p = x := by
  obtain ⟨i,j,k,h⟩ := vertex (fun t => wall w (N.index t)) e
  exact ⟨_,candidate w (N.index i) (N.index j) (N.index k),h⟩

end PolyHex.Prescribed.Unnumbered.RatGeom
