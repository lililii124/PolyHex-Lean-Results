import BendIndex

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

theorem slab_test (x : X) (k : Fin 2) : x ∈ slab k ↔
    x ∈ cube ∧ (if k = 0 then x 0 ≤ 1/2 else 1/2 ≤ x 0) := by
  change ( (∀ i, half (bottom k) i ≤ x i) ∧ (∀ i, x i ≤ half (top k) i) ) ↔
    ((∀ i, (0:X) i ≤ x i) ∧ (∀ i, x i ≤ (1:X) i)) ∧ _
  fin_cases k <;>
    norm_num [Fin.forall_fin_succ,half,bottom,top] <;> constructor <;>
    intro h <;> (repeat' apply And.intro) <;> linarith

theorem cover (x) : x ∈ cube ↔ ∃ k, x ∈ slab k := by
  constructor
  · intro m
    rcases le_total (x 0) (1/2:ℝ) with l|r
    · exact ⟨0,(slab_test x 0).mpr ⟨m,by simpa using l⟩⟩
    exact ⟨1,(slab_test x 1).mpr ⟨m,by simpa using r⟩⟩
  rintro ⟨k,h⟩
  exact ((slab_test x k).mp h).1

theorem tile_cube {x f} (h : x ∈ tile f) : x ∈ cube :=
  (cover x).mpr ⟨_,((tile_test x f).mp h).1⟩

theorem find : ∀ (i : Fin 3) (b : Bool) (k : Fin 2),
    (i = 0 → k = if b then 1 else 0) →
    ∃ f, fixedAxis f = i ∧ upper f = b ∧ parent f = k := by decide

theorem skin (x : X) : x ∈ frontier cube ↔ ∃ f, x ∈ tile f := by
  rw [CubeExample.cube_frontier]
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨k,hk⟩ := (cover x).mp h
    have r : CubeExample.axis j = 0 → k = if CubeExample.high j then 1 else 0 := by
      intro eq
      rw [eq] at e
      have a := ((slab_test x k).mp hk).2
      fin_cases k <;> cases b : CubeExample.high j <;>
        norm_num [b,CubeExample.val] at e a ⊢ <;> linarith
    obtain ⟨f,p,q,t⟩ := find _ _ _ r
    exact ⟨f,(tile_test x f).mpr (by rw [p,q,t]; exact ⟨hk,e⟩)⟩
  rintro ⟨f,h⟩
  obtain ⟨j,p,q⟩ := CubeExample.side_index (fixedAxis f) (upper f)
  exact ⟨j,tile_cube h,by rw [p,q]; exact ((tile_test x f).mp h).2⟩

theorem lock {x y z : ℝ} (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ab : a+b=1)
    (u : x ≤ z) (v : y ≤ z) (w : z ≤ a*x+b*y) : x = z := by
  refine le_antisymm u (le_of_not_gt fun e => ?_)
  linarith only [mul_lt_mul_of_pos_left e ha,mul_le_mul_of_nonneg_left v hb.le,
    congrArg (fun t : ℝ => t*z) ab,w]

theorem freeze {x y z : ℝ} (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ab : a+b=1)
    (u : z ≤ x) (v : z ≤ y) (w : a*x+b*y ≤ z) : x = z := by
  refine le_antisymm (le_of_not_gt fun e => ?_) u
  linarith only [mul_lt_mul_of_pos_left e ha,mul_le_mul_of_nonneg_left v hb.le,
    congrArg (fun t : ℝ => t*z) ab,w]

theorem locked {x y : X} {f g : Fin 10} (p : x ∈ tile f) (q : y ∈ tile f)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ab : a+b=1)
    (t : a • x + b • y ∈ tile g) : x ∈ tile g := by
  obtain ⟨s,e⟩ := (tile_test _ g).mp t
  have l := ((slab_test x _).mp ((tile_test _ f).mp p).1).2
  have r := ((slab_test y _).mp ((tile_test _ f).mp q).1).2
  have z := ((slab_test _ _).mp s).2
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at z e
  refine (tile_test x g).mpr ⟨(slab_test _ _).mpr ⟨tile_cube p,?_⟩,?_⟩
  · by_cases u : parent f = 0 <;> by_cases v : parent g = 0 <;> simp only [u,v,if_true,if_false] at l r z ⊢
    · exact l
    · exact (lock a b ha hb ab l r z).ge
    · exact (freeze a b ha hb ab l r z).le
    · exact l
  cases h : upper g <;> simp only [h,CubeExample.val,Bool.false_eq_true,if_false,if_true] at e ⊢
  · exact freeze a b ha hb ab ((tile_cube p).1 _) ((tile_cube q).1 _) e.le
  · exact lock a b ha hb ab ((tile_cube p).2 _) ((tile_cube q).2 _) e.ge

end
end PolyHex.Prescribed.Unnumbered.Bend
