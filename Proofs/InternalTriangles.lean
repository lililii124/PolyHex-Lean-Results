import LocalRefinement
import TetSkin
import FlagContact

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical

variable {m : ℕ} {R : Set X} {C : TetCover m R} {i j : Fin m}

private noncomputable def middle (x y : X) := (1/2 : ℝ) • x + (1/2 : ℝ) • y

private theorem between (x y : X) : middle x y ∈ openSegment ℝ x y :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

private theorem force {A B : Set X} {t : Fin 3 → X}
    (s : Tri t ⊆ A) (h : IsExtreme ℝ A B)
    (m : middle (t 0) (middle (t 1) (t 2)) ∈ B) :
    ({t 0,t 1,t 2} : Set X) ⊆ B := by
  have ht (k) : t k ∈ Tri t := subset_convexHull ℝ _ (mem_range_self k)
  have mid : middle (t 1) (t 2) ∈ Tri t :=
    (convex_convexHull ℝ _).openSegment_subset (ht 1) (ht 2) (between _ _)
  obtain ⟨x,o⟩ := h.2 (s (ht 0)) (s mid) m (between _ _)
  obtain ⟨y,z⟩ := h.2 (s (ht 1)) (s (ht 2)) o (between _ _)
  exact insert_subset_iff.mpr ⟨x,insert_subset_iff.mpr ⟨y,singleton_subset_iff.mpr z⟩⟩

/-- An independent common triangle of two distinct tetrahedra contains
a point in the interior of their complex. It cannot be a boundary patch. -/
theorem shared {t : Fin 3 → X} (hi : AffineIndependent ℝ t)
    (d : j ≠ i) (a : Tri t ⊆ Tet (C.v i)) (b : Tri t ⊆ Tet (C.v j)) :
    ¬ Tri t ⊆ frontier R := by
  let z := middle (t 0) (middle (t 1) (t 2))
  have ht (k) : t k ∈ Tri t := subset_convexHull ℝ _ (mem_range_self k)
  have hz : z ∈ Tri t := (convex_convexHull ℝ _).openSegment_subset (ht 0)
    ((convex_convexHull ℝ _).openSegment_subset (ht 1) (ht 2) (between _ _)) (between _ _)
  have free : z ∉ TetSeal.edges C.v := by
    rintro ⟨r,k,l,e⟩
    have sub : ({C.v r k,C.v r l} : Set X) ⊆ range (C.v r) :=
      insert_subset_iff.mpr ⟨mem_range_self _,singleton_subset_iff.mpr (mem_range_self _)⟩
    have ex := FlagContact.vertex_face (C.rank r) sub
    have inside : z ∈ Tet (C.v r) := ex.1 e
    have f := force a (C.meet i r) ⟨a hz,inside⟩
    have s : Tri t ⊆ Tet (C.v r) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨u,rfl⟩
      exact (f (show t u ∈ ({t 0,t 1,t 2} : Set X) from by fin_cases u <;> simp)).2
    have inc := force s ex e
    have tri : t = ![t 0,t 1,t 2] := by funext k; fin_cases k <;> rfl
    have ind : AffineIndependent ℝ ![t 0,t 1,t 2] := (congrArg (AffineIndependent ℝ) tri).mp hi
    exact affineIndependent_iff_not_collinear_set.mp ind (collinear_of_span
      (collinear_pair ℝ _ _) (inc.trans (convexHull_subset_affineSpan _)))
  have h := TetSeal.inside_pair C.v C.rank C.meet C.unique free d (a hz) (b hz)
  rw [C.cover] at h
  exact fun ext => (ext hz).2 h

end PolyHex.Prescribed.Unnumbered.LocalScheme
