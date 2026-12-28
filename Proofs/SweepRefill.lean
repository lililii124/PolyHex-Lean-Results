import SweepChoice

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

open scoped Classical
variable {n U : ℕ} {S W : Set X} {h : Shell S n}

theorem side_chart (Q : Grid K F q) (diag) (j : Fin F × Bool) (f : W.Finite) :
    Nonempty (Chart (Q.triangle diag j) W) := by
  rw [Grid.triangle,← half_hull]
  exact coordinates (half_independent _ _ _) f

theorem cone_vertex {w u : Fin 4 → X} (i : AffineIndependent ℝ w)
    (e : Tet u = Tet w) (a : Fin 4) : w a ∈ range u := by
  have ex := PyramidFaces.subset_extreme i (singleton_subset_iff.mpr (mem_range_self a))
  rw [convexHull_singleton] at ex
  change IsExtreme ℝ (Tet w) {w a} at ex
  rw [← e] at ex
  exact extremePoints_convexHull_subset (isExtreme_singleton.mp ex)

theorem mark {s : Refined Q diag U} (g : h.Filling)
    (f : Fin n → Fin U) (eq : ∀ i, Tet (s.vertices (f i)) = Tet (g.vertices i))
    (D : Chart (Q.triangle diag j) W) (i : Fin n)
    (side : Tri (h.vertices i) ⊆ Q.triangle diag j)
    (old : range (h.vertices i) ⊆ W) :
    ∃ p : ↥W, ∃ b, D.Hits p.val b (Tet (g.vertices i)) ∧
      ∀ k, D.Hits p.val b (Tet (g.vertices k)) → Tri (h.vertices i) ⊆ Tri (h.vertices k) := by
  have z (a : Fin 3) : h.vertices i a ∈ Q.triangle diag j ∩ range (s.vertices (f i)) :=
    ⟨side (subset_convexHull ℝ _ (mem_range_self a)),
      cone_vertex (g.independent i) (eq i) a.succ⟩
  have m (a : Fin 3) := old (mem_range_self a)
  have inj := (h.independent i).injective
  obtain ⟨p,u,b,l,e⟩ := charge D (t:=s) (i:=f i) (z 0) (z 1) (z 2) (m 0) (m 1) (m 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  rw [eq] at l
  refine ⟨⟨p,u⟩,b,l,fun k a => ?_⟩
  have sub : Tri (h.vertices i) ⊆ Tet (s.vertices (f k)) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    apply Subset.trans _ (e (f k) (by rw [eq]; exact a))
    rintro _ ⟨r,rfl⟩
    fin_cases r <;> simp
  rw [eq] at sub
  rw [← g.back k]
  exact subset_inter sub (h.on_frontier i)

theorem patch_data (hv : v ∈ t.Extra) (pieces : t.Patches v) (a : Refined.Through Q diag v)
    (k : Fin (pieces a).count) {w : Fin 3 → X} (kw : AffineIndependent ℝ w) (e : Tri w = Tri ((pieces a).vertices k)) :
    Tri w ⊆ Q.triangle diag a.val ∧ range w ⊆ (mates t v : Set X) := by
  refine ⟨e.subset.trans ((pieces a).sub k),?_⟩
  have gen : range ((pieces a).vertices k) ⊆ (mates t v : Set X) := by
    rintro _ ⟨i,rfl⟩
    exact old_mate hv pieces a k i
  apply Subset.trans _ gen
  rintro _ ⟨i,rfl⟩
  obtain ⟨p,_,hi⟩ := TrianglePlanes.fourth w kw
  let b := (Fin.cons p w : Fin 4 → X)
  have sub : Tri w ⊆ Tet b := convexHull_mono (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.succ,rfl⟩)
  have hit : w i ∈ range b := ⟨i.succ,rfl⟩
  have ext := PyramidFaces.subset_extreme hi (singleton_subset_iff.mpr hit)
  rw [convexHull_singleton] at ext
  have ex : w i ∈ (Tri w).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset sub
      ⟨subset_convexHull ℝ _ (mem_range_self i),isExtreme_singleton.mp ext⟩
  rw [e] at ex
  exact extremePoints_convexHull_subset ex


end PolyHex.Prescribed.Unnumbered.Sweep
