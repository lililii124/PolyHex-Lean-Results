import TopologicalMesh
namespace PolyHex.Prescribed.Unnumbered.FacetChart
open Cubical Set CubeExample HexSupport
noncomputable section
def lo (i : Fin 3) : Fin 6 := wall (false,false,false) i
def hi (i : Fin 3) : Fin 6 := wall (true,true,true) i

theorem low : ∀ i u, On (lo i) u ↔ coords u i = false := by decide
theorem highSide : ∀ i u, On (hi i) u ↔ coords u i = true := by decide
theorem lookup : ∀ f, (high f = false → f = lo (axis f)) ∧
    (high f = true → f = hi (axis f)) := by decide

variable {p : Corner → X} (P : Planes p)

def slack (f : Fin 6) (x : X) := P.cut f x - P.rhs f
def width (i : Fin 3) (x : X) := slack P (lo i) x + slack P (hi i) x
def coord (x : X) : X := fun i => slack P (lo i) x / width P i x

theorem nonneg {x} (h : x ∈ body p) (f) : 0 ≤ slack P f x :=
  sub_nonneg.mpr (P.minimal f h)

theorem positive (i) {x} (h : x ∈ body p) : 0 < width P i x := by
  have sub : range p ⊆ {z | P.rhs (lo i) + P.rhs (hi i) < (P.cut (lo i) + P.cut (hi i)) z} := by
    rintro _ ⟨u,rfl⟩
    cases he : coords u i
    · exact add_lt_add_of_le_of_lt (P.lower _ _) (P.pos _ _ (by rw [highSide,he]; decide))
    · exact add_lt_add_of_lt_of_le (P.pos _ _ (by rw [low,he]; decide)) (P.lower _ _)
  have q : P.rhs (lo i) + P.rhs (hi i) < P.cut (lo i) x + P.cut (hi i) x :=
    convexHull_min sub (convex_halfSpace_gt (P.cut (lo i) + P.cut (hi i)).isLinear _) h
  unfold width slack
  linarith only [q]

theorem cont : ContinuousOn (coord P) (body p) := by
  apply continuousOn_pi.mpr
  have s (f) : Continuous (slack P f) :=
    (P.cut f).continuous_of_finiteDimensional.sub continuous_const
  intro i
  exact (s _).continuousOn.div ((s _).add (s _)).continuousOn
    (fun _ hx => (positive P i hx).ne')

theorem into {x} (h : x ∈ body p) : coord P x ∈ cube := by
  refine ⟨fun i => div_nonneg (nonneg P h _) (positive P i h).le,fun i => ?_⟩
  apply (div_le_iff₀ (positive P i h)).mpr
  rw [Pi.one_apply,one_mul]
  exact le_add_of_nonneg_right (nonneg P h _)

theorem zero {x} (h : x ∈ body p) (i) : coord P x i = 0 ↔ P.cut (lo i) x = P.rhs (lo i) := by
  rw [coord,div_eq_iff (positive P i h).ne',zero_mul,slack,sub_eq_zero]

theorem one {x} (h : x ∈ body p) (i) : coord P x i = 1 ↔ P.cut (hi i) x = P.rhs (hi i) := by
  rw [coord,div_eq_iff (positive P i h).ne',one_mul,width]
  unfold slack
  constructor <;> intro q <;> linarith only [q]

theorem vertex (u) : coord P (p u) = corner u := by
  funext i
  rw [corner]
  cases h : coords u i
  · exact (zero P (mem_body p u) i).mpr (P.eq _ _ ((low _ _).mpr h))
  · exact (one P (mem_body p u) i).mpr (P.eq _ _ ((highSide _ _).mpr h))

theorem face (f) {x} (h : x ∈ body p) : coord P x ∈ side f ↔ x ∈ sideBody p f := by
  rw [side,mem_setOf_eq,and_iff_right (into P h),P.side_eq,mem_inter_iff,and_iff_right h,mem_setOf_eq]
  cases e : high f
  · exact (zero P h (axis f)).trans (by rw [← (lookup f).1 e])
  · exact (one P h (axis f)).trans (by rw [← (lookup f).2 e])

def rows (z : X) : X →ₗ[ℝ] X :=
  LinearMap.pi fun i => P.cut (lo i) - z i • (P.cut (lo i) + P.cut (hi i))
def level (z : X) (i : Fin 3) := P.rhs (lo i) - z i * (P.rhs (lo i) + P.rhs (hi i))

theorem row_iff {x} (h : x ∈ body p) (z : X) (i) :
    coord P x i = z i ↔ rows P z x i = level P z i := by
  rw [coord,div_eq_iff (positive P i h).ne']
  change _ ↔ P.cut (lo i) x - z i * (P.cut (lo i) x + P.cut (hi i) x) = _
  unfold width slack level
  constructor <;> intro e <;> linarith only [e]

theorem mix {x y} (hx : x ∈ body p) (hy : y ∈ body p) (i : Fin 3)
    (a : coord P x i = 0) (b : coord P y i = 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ w ∈ body p, coord P w i = t ∧ ∀ j, coord P x j = coord P y j → coord P w j = coord P x j := by
  have inc : segment ℝ x y ⊆ body p := (convex_convexHull ℝ _).segment_subset hx hy
  have co := (continuous_apply i).comp_continuousOn ((cont P).mono inc)
  obtain ⟨w,hw,eq⟩ := (convex_segment (𝕜:=ℝ) x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) co (show t ∈ Icc (coord P x i) (coord P y i)
      from by rw [a,b]; exact ht)
  refine ⟨w,inc hw,eq,fun j same => ?_⟩
  have u := (row_iff P hx (coord P x) j).mp rfl
  have v := (row_iff P hy (coord P x) j).mp same.symm
  apply (row_iff P (inc hw) (coord P x) j).mpr
  obtain ⟨r,s,_,_,rs,rfl⟩ := hw
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,u,v,← add_smul,rs,one_smul]

theorem onto {z} (h : z ∈ cube) : ∃ x ∈ body p, coord P x = z := by
  have oneAxis (b c : Bool) : ∃ x ∈ body p, coord P x 0 = z 0 ∧
      coord P x 1 = val b ∧ coord P x 2 = val c := by
    obtain ⟨w,hw,w0,keep⟩ := mix P (mem_body p (false,b,c)) (mem_body p (true,b,c)) 0
      (by rw [vertex]; rfl) (by rw [vertex]; rfl) (show z 0 ∈ Icc (0:ℝ) 1 from ⟨h.1 0,h.2 0⟩)
    rw [vertex,vertex] at keep
    exact ⟨w,hw,w0,keep 1 rfl,keep 2 rfl⟩
  have twoAxes (c : Bool) : ∃ x ∈ body p, coord P x 0 = z 0 ∧
      coord P x 1 = z 1 ∧ coord P x 2 = val c := by
    obtain ⟨x,hx,a,b,d⟩ := oneAxis false c
    obtain ⟨y,hy,e,f,g⟩ := oneAxis true c
    obtain ⟨w,hw,w1,keep⟩ := mix P hx hy 1 b f (show z 1 ∈ Icc (0:ℝ) 1 from ⟨h.1 1,h.2 1⟩)
    exact ⟨w,hw,(keep 0 (a.trans e.symm)).trans a,w1,(keep 2 (d.trans g.symm)).trans d⟩
  obtain ⟨x,hx,a,b,d⟩ := twoAxes false
  obtain ⟨y,hy,e,f,g⟩ := twoAxes true
  obtain ⟨w,hw,w2,keep⟩ := mix P hx hy 2 d g (show z 2 ∈ Icc (0:ℝ) 1 from ⟨h.1 2,h.2 2⟩)
  refine ⟨w,hw,?_⟩
  funext j
  fin_cases j
  · exact (keep 0 (a.trans e.symm)).trans a
  · exact (keep 1 (b.trans f.symm)).trans b
  · exact w2

theorem rows_injective {z} (h : z ∈ cube) : Function.Injective (rows P z) := by
  obtain ⟨x,hx,ex⟩ := onto P h
  have g (i : Fin 3) : ∃ v, rows P z v i ≠ 0 ∧ ∀ j, j ≠ i → rows P z v j = 0 := by
    let b : ℝ := if z i = 0 then 1 else 0
    have ne : b ≠ z i := by
      unfold b
      split
      · rename_i e
        rw [e]
        exact one_ne_zero
      · rename_i e
        exact Ne.symm e
    have hb : b ∈ Icc (0:ℝ) 1 := by unfold b; split <;> norm_num
    let u := fun j => if j = i then b else z j
    have hu : u ∈ cube := by
      have bounds (j) : u j ∈ Icc (0:ℝ) 1 := by
        by_cases e : j = i
        · simpa only [u,if_pos e] using hb
        · rw [show u j = z j from if_neg e]
          exact ⟨h.1 j,h.2 j⟩
      exact ⟨fun j => (bounds j).1,fun j => (bounds j).2⟩
    obtain ⟨y,hy,ey⟩ := onto P hu
    refine ⟨y-x,?_,?_⟩
    · rw [map_sub,Pi.sub_apply,(row_iff P hx z i).mp (congrFun ex i),Ne,sub_eq_zero,← row_iff P hy,
        ey,show u i = b from if_pos rfl]
      exact ne
    · intro j e
      rw [map_sub,Pi.sub_apply,(row_iff P hx z j).mp (congrFun ex j),sub_eq_zero,← row_iff P hy,ey]
      exact if_neg e
  choose v diag off using g
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  refine ⟨∑ i, (y i / rows P z (v i) i) • v i,?_⟩
  funext i
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (diag i)]
  · intro j _ ne
    rw [map_smul,Pi.smul_apply,off j i ne.symm,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem injective : InjOn (coord P) (body p) := by
  intro x hx y hy e
  apply rows_injective P (into P hy)
  funext i
  exact ((row_iff P hx _ i).mp (congrFun e i)).trans ((row_iff P hy _ i).mp rfl).symm
end
end PolyHex.Prescribed.Unnumbered.FacetChart
