import SweepRays

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

variable {S V : Set X}
variable (D : Chart S V)

def Paid (t : Refined Q diag T) (i : Fin T) (A : Set X) :=
  ∃ p ∈ V, ∃ b : Bool, D.Hits p b (Tet (t.vertices i)) ∧
    ∀ k, D.Hits p b (Tet (t.vertices k)) → A ⊆ Tet (t.vertices k)

theorem credit {i : Fin T} {A : Set X} (m : A ⊆ {x,y,z})
    (a : x ∈ S ∩ range (t.vertices i)) (c : y ∈ S ∩ range (t.vertices i))
    (e : z ∈ S ∩ range (t.vertices i)) (v : y ∈ V)
    (l : D.H x < D.H y) (u : D.H y < D.H z) : Paid D t i A := by
  obtain ⟨r,mid,eq⟩ := between D.H (D.H y) l u
  have rx := openSegment_subset_segment ℝ _ _ mid
  have sx := D.convex.segment_subset a.1 e.1 rx
  have ax : x ∈ Tet (t.vertices i) := subset_convexHull ℝ _ a.2
  have ex : z ∈ Tet (t.vertices i) := subset_convexHull ℝ _ e.2
  have cy : y ∈ Tet (t.vertices i) := subset_convexHull ℝ _ c.2
  have cr : r ∈ Tet (t.vertices i) := (convex_convexHull ℝ _).segment_subset ax ex rx
  have n : D.N r ≠ D.N y := by
    intro h
    have same := D.separate r sx y c.1 eq h
    have sing := PyramidFaces.subset_extreme (t.independent i) (singleton_subset_iff.mpr c.2)
    rw [convexHull_singleton] at sing
    have g : x = y := (sing.2 ax ex (show r ∈ ({y}:Set X) from same) mid).1
    exact l.ne (congrArg _ g)
  have tag : ∃ b, D.Ray y b r := by
    rcases lt_or_gt_of_ne n with lt|gt
    · exact ⟨false,sx,eq,lt⟩
    exact ⟨true,sx,eq,gt⟩
  obtain ⟨b,h⟩ := tag
  refine ⟨y,v,b,⟨cy,r,cr,h⟩,?_⟩
  intro k hit
  have point := D.transfer c.1 cy cr h hit
  have both := (t.contact i k).2 ax ex ⟨cr,point⟩ mid
  exact m.trans (insert_subset both.1.2 (insert_subset hit.1 (singleton_subset_iff.mpr both.2.2)))

theorem sort_three (a b c : ℝ) (x : a ≠ b) (y : b ≠ c) (z : a ≠ c) :
    (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨ (b<c ∧ c<a) ∨
    (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by
  rcases lt_or_gt_of_ne x with x|x
  · rcases lt_or_gt_of_ne y with y|y
    · exact Or.inl ⟨x,y⟩
    rcases lt_or_gt_of_ne z with z|z
    · exact Or.inr (Or.inl ⟨z,y⟩)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z,x⟩))))
  rcases lt_or_gt_of_ne y with y|y
  · rcases lt_or_gt_of_ne z with z|z
    · exact Or.inr (Or.inr (Or.inl ⟨x,z⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y,z⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y,x⟩))))

theorem charge {i : Fin T} (a : x ∈ S ∩ range (t.vertices i))
    (c : y ∈ S ∩ range (t.vertices i)) (e : z ∈ S ∩ range (t.vertices i))
    (p : x ∈ V) (q : y ∈ V) (r : z ∈ V) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    Paid D t i {x,y,z} := by
  have g := sort_three (D.H x) (D.H y) (D.H z) (fun n => xy (D.distinct p q n))
    (fun n => yz (D.distinct q r n)) (fun n => xz (D.distinct p r n))
  rcases g with k|k|k|k|k|k
  · exact credit D (Subset.refl _) a c e q k.1 k.2
  · exact credit D (by intro s; simp only [mem_insert_iff,mem_singleton_iff]; tauto) a e c r k.1 k.2
  · exact credit D (by intro s; simp only [mem_insert_iff,mem_singleton_iff]; tauto) c a e p k.1 k.2
  · exact credit D (by intro s; simp only [mem_insert_iff,mem_singleton_iff]; tauto) c e a r k.1 k.2
  · exact credit D (by intro s; simp only [mem_insert_iff,mem_singleton_iff]; tauto) e a c p k.1 k.2
  exact credit D (by intro s; simp only [mem_insert_iff,mem_singleton_iff]; tauto) e c a q k.1 k.2

end PolyHex.Prescribed.Unnumbered.Sweep
