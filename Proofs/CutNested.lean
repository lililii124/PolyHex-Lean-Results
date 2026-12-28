import CutCoordinates

namespace PolyHex.Prescribed.Unnumbered.OrderedCut
open Set Cubical TrianglePlanes
variable {v w : Fin 4 → X} {M : Fin 4 → X →ₗ[ℝ] ℝ} {c : Fin 4 → ℝ}

def suffix (w : Fin 4 → X) (iv : AffineIndependent ℝ v) (k : Fin 4) : Prop :=
  ∃ x ∈ Tet w, (∀ j, j < k → bary iv x j = 0) ∧ ∀ j, k ≤ j → 0 < bary iv x j

theorem step (iv : AffineIndependent ℝ v) (p : Triangular v M c)
    (q : Triangular w M c) (k : Fin 3) (h : suffix (w:=w) iv k.succ) :
    suffix (w:=w) iv k.castSucc := by
  have nextval : k.succ.val = k.castSucc.val + 1 := rfl
  obtain ⟨x,hx,z,pos⟩ := h
  let U := ⋂ i : {i : Fin 4 // k.succ ≤ i}, {y | 0 < bary iv y i.val}
  have op : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_bary iv i.val)
  have xu : x ∈ U := mem_iInter.mpr fun i => pos _ i.property
  obtain ⟨_,hu,a,b,ha,hb,s,rfl⟩ := FacetGeometry.near_point op xu (w k.castSucc)
  obtain ⟨zero,vp⟩ := triangular_coeff iv p q k.castSucc
  have m : w k.castSucc ∈ Tet w := subset_convexHull ℝ _ (mem_range_self k.castSucc)
  refine ⟨_,convex_convexHull ℝ (range w) hx m ha.le hb.le s,?_,?_⟩
  · intro i l
    rw [bary_line iv _ _ s,z i (by omega),zero i l,mul_zero,mul_zero,add_zero]
  intro i l
  rcases eq_or_lt_of_le l with he|lt
  · subst i
    rw [bary_line iv _ _ s,z k.castSucc (by omega),mul_zero,zero_add]
    exact mul_pos hb vp
  exact mem_iInter.mp hu ⟨i,by omega⟩

theorem overlap (iv : AffineIndependent ℝ v) (p : Triangular v M c)
    (q : Triangular w M c) : ∃ x ∈ Tet w, x ∈ interior (Tet v) := by
  obtain ⟨z,t⟩ := triangular_coeff iv p q 3
  have base : suffix (w:=w) iv 3 := by
    refine ⟨w 3,subset_convexHull ℝ _ (mem_range_self 3),z,?_⟩
    intro j l
    obtain rfl : j = 3 := by omega
    exact t
  have r : suffix (w:=w) iv 0 := step iv p q 0 (step iv p q 1 (step iv p q 2 base))
  obtain ⟨x,h,_,b⟩ := r
  exact ⟨x,h,inside iv x (fun i => b i (by omega))⟩

theorem contains (iv : AffineIndependent ℝ v) (p : Triangular v M c)
    (q : Triangular w M c) (e : IsExtreme ℝ (Tet v) (Tet v ∩ Tet w)) :
    Tet v ⊆ Tet w := by
  obtain ⟨x,m,i⟩ := overlap iv p q
  exact (FacetGeometry.extreme_interior e i ⟨interior_subset i,m⟩).symm.subset.trans inter_subset_right

end PolyHex.Prescribed.Unnumbered.OrderedCut
