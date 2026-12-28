import InternalTriangles

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical TileRule

variable {n : ℕ} {R : Set X} {ts : Table} {v : ℕ → X} {C : TetCover ts.length R}
  {Z : TileRule.Relation} {c : ℕ → ℕ}

theorem Placed.no_repeat (place : Placed n ts C v) : ts.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j eq
  apply C.unique
  change Tet (C.v i) = Tet (C.v j)
  rw [place.atRow,place.atRow,eq]

theorem Placed.inside {u} (p : Placed n ts C v) (h : Inside ts u) :
    ∃ i j : Fin ts.length, j ≠ i ∧ incident u (ts.get i) = true ∧ incident u (ts.get j) = true := by
  rw [Inside,List.countP_eq_length_filter,List.length_eq_two] at h
  obtain ⟨a,b,e⟩ := h
  have nd := p.no_repeat.filter (incident u)
  rw [e] at nd
  have ma := List.mem_filter.mp (show a ∈ ts.filter (incident u) from by rw [e]; simp)
  have mb := List.mem_filter.mp (show b ∈ ts.filter (incident u) from by rw [e]; simp)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ma.1
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mb.1
  refine ⟨i,j,?_,ma.2,mb.2⟩
  rintro rfl
  simp at nd

theorem row_mem {t : Row} {x : ℕ} (h : x ∈ vertices t) : x ∈ range (node t) := by
  simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem Placed.contains_triangle {u : Face} (p : Placed n ts C v) {t : Fin 3 → X}
    (e : key v u = (({t 1,t 2} : Set X),t 0)) {i}
    (m : incident u (ts.get i) = true) : Tri t ⊆ Tet (C.v i) := by
  simp only [incident,Bool.and_eq_true] at m
  have has (x : ℕ) (mem : (vertices (ts.get i)).contains x = true) :
      v x ∈ range (C.v i) := by
    rw [p.atRow]
    obtain ⟨j,hj⟩ := row_mem (t := ts.get i) (x := x) (by simpa using mem)
    exact ⟨j,congrArg v hj⟩
  have pair : ({t 1,t 2} : Set X) ⊆ range (C.v i) := by
    have ep : ({t 1,t 2} : Set X) = {v u.1.1,v u.1.2} := congrArg Prod.fst e.symm
    rw [ep]
    exact insert_subset_iff.mpr ⟨has _ m.1.1,singleton_subset_iff.mpr (has _ m.1.2)⟩
  have s : t 0 ∈ range (C.v i) :=
    (show v u.2 = t 0 from congrArg Prod.snd e) ▸ (has _ m.2)
  apply convexHull_mono
  rintro _ ⟨k,rfl⟩
  fin_cases k
  · exact s
  · exact pair (mem_insert _ _)
  · exact pair (mem_insert_of_mem _ (mem_singleton _))

theorem Placed.clear (p : Placed n ts C v) {t : Fin 3 → X}
    (ind : AffineIndependent ℝ t) (skin : Tri t ⊆ frontier R) :
    ¬ Touches n ts v (({t 1,t 2} : Set X),t 0) := by
  rintro ⟨u,_,h,e⟩
  obtain ⟨i,j,ne,a,b⟩ := p.inside h
  exact shared ind ne (p.contains_triangle e a) (p.contains_triangle e b) skin

def BoundaryData (C : TetCover ts.length R) (Z : TileRule.Relation) (w : Weight)
    {I : Type} (L : HexFilling R I) : Prop :=
  ∀ t : Fin 3 → X, AffineIndependent ℝ t → Tri t ⊆ frontier R →
    (∃ i, range t ⊆ range (C.v i)) → ¬ Z (t 0) (t 1) → Z (t 1) (t 2) →
      Mixed w L (t 0) (t 1) (t 2)

theorem Placed.fill (p : Placed n ts C v)
    (check : ∀ t ∈ ts, Checked n c t) (ok : Solvable RealWeights.arithmetic c ts)
    (lab : ColorChart n v c Z) (w : Weight) :
    ∃ L : HexFilling R (Fin (budget c ts)), BoundaryData (ts := ts) C Z w L := by
  obtain ⟨g,off,ends,L,showing⟩ := p.refine check ok lab w
  refine ⟨L,?_⟩
  intro t ht skin occ a b
  have h := showing t ht occ a b
  unfold Mixed at h
  rw [off _ _ (p.clear ht skin),ends {t 1,t 2} (t 1) (by simp),
    ends {t 1,t 2} (t 2) (by simp)] at h
  exact h

end PolyHex.Prescribed.Unnumbered.LocalScheme
