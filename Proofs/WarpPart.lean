import WarpData
namespace PolyHex.Prescribed.Unnumbered.Warp
open Set Cubical BoundaryQuads
noncomputable section
set_option maxHeartbeats 3200000

theorem blend (g : Tuple) (i j k : Fin 4) (x : X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ 1-a-b)
    (eq : x = a • g i + (1-a-b) • g j + b • g k) : x ∈ body g := by
  let r : Fin 3 → ℝ := ![a,1-a-b,b]
  let z : Fin 3 → X := ![g i,g j,g k]
  have hr : ∀ u ∈ Finset.univ, 0 ≤ r u := by
    intro u _
    fin_cases u
    · exact ha
    · exact hc
    · exact hb
  have sum : ∑ u, r u = 1 := by rw [Fin.sum_univ_three]; simp [r]; ring
  have hz : ∀ u ∈ Finset.univ, z u ∈ body g := by
    intro u _
    apply subset_convexHull ℝ _
    fin_cases u <;> exact mem_range_self _
  have m := (convex_convexHull ℝ (range g)).sum_mem hr sum hz
  rw [Fin.sum_univ_three] at m
  rw [eq]
  exact m

theorem feasible {x : X} (h : x ∈ solid) (i : Fin 10) : rhs i ≤ L i x := h i

theorem fill0 (x : X) (hx : x ∈ solid) (eq : L 0 x = rhs 0) :
    x ∈ body (quad 0) := by
  have h2 := feasible hx 2
  have h3 := feasible hx 3
  have h4 := feasible hx 4
  have h5 := feasible hx 5
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h2 h3 h4 h5
  by_cases h : 0 ≤ 1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26)
  ·
    refine blend (quad 0) 0 1 2 x (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26)
      (by linarith only [h3]) (by linarith only [h2]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) * ((-1 : ℤ) : ℝ) +
        (1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26)) * ((5 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) * ((-4 : ℤ) : ℝ) +
        (1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26)) * ((-6 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) * ((4 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) * ((-2 : ℤ) : ℝ) +
        (1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26)) * ((-2 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) * ((-2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 0) 0 3 2 x (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26)
      (by linarith only [h4]) (by linarith only [h5]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) * ((-1 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26)) * ((-5 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) * ((-4 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26)) * ((6 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) * ((4 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) * ((-2 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26)) * ((-2 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) * ((-2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill3 (x : X) (hx : x ∈ solid) (eq : L 3 x = rhs 3) :
    x ∈ body (quad 3) := by
  have h0 := feasible hx 0
  have h4 := feasible hx 4
  have h7 := feasible hx 7
  have h2 := feasible hx 2
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h0 h4 h7 h2
  by_cases h : 0 ≤ 1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)
  ·
    refine blend (quad 3) 0 1 2 x (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) ((0 + 0 + (1) * x 2 + 2) / 3)
      (by linarith only [h4]) (by linarith only [h0]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) * ((5 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)) * ((1 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 3) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) * ((-6 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)) * ((4 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 3) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) * ((-2 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)) * ((-2 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 3) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 3) 0 3 2 x (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104)
      (by linarith only [h7]) (by linarith only [h2]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) * ((5 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104)) * ((13 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) * ((-6 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104)) * ((-13 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) * ((-2 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 44) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104)) * ((-1 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 104) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
end
end PolyHex.Prescribed.Unnumbered.Warp
