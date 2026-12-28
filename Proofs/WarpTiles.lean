import WarpPart
namespace PolyHex.Prescribed.Unnumbered.Warp
open Set Cubical BoundaryQuads
noncomputable section
set_option maxHeartbeats 3200000

theorem fill1 (x : X) (hx : x ∈ solid) (eq : L 1 x = rhs 1) :
    x ∈ body (quad 1) := by
  have h6 := feasible hx 6
  have h7 := feasible hx 7
  have h8 := feasible hx 8
  have h9 := feasible hx 9
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h6 h7 h8 h9
  by_cases h : 0 ≤ 1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)
  ·
    refine blend (quad 1) 0 1 2 x (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)
      (by linarith only [h7]) (by linarith only [h6]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) * ((-8 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)) * ((1 : ℤ) : ℝ) +
        (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182) * ((8 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) * ((-11 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)) * ((-10 : ℤ) : ℝ) +
        (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182) * ((11 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) * ((2 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)) * ((2 : ℤ) : ℝ) +
        (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 1) 0 3 2 x (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)
      (by linarith only [h8]) (by linarith only [h9]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) * ((-8 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)) * ((-1 : ℤ) : ℝ) +
        (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26) * ((8 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) * ((-11 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)) * ((10 : ℤ) : ℝ) +
        (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26) * ((11 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) * ((2 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)) * ((2 : ℤ) : ℝ) +
        (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill2 (x : X) (hx : x ∈ solid) (eq : L 2 x = rhs 2) :
    x ∈ body (quad 2) := by
  have h0 := feasible hx 0
  have h3 := feasible hx 3
  have h6 := feasible hx 6
  have h5 := feasible hx 5
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h0 h3 h6 h5
  by_cases h : 0 ≤ 1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)
  ·
    refine blend (quad 2) 0 1 2 x (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) ((0 + 0 + (1) * x 2 + 2) / 1)
      (by linarith only [h3]) (by linarith only [h0]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) * ((-1 : ℤ) : ℝ) +
        (1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)) * ((5 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 1) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) * ((-4 : ℤ) : ℝ) +
        (1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)) * ((-6 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 1) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) * ((-2 : ℤ) : ℝ) +
        (1 - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)) * ((-2 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 1) * ((-1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 2) 0 3 2 x (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78)
      (by linarith only [h6]) (by linarith only [h5]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) * ((-1 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78)) * ((-13 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) * ((-4 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78)) * ((-13 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) * ((-2 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 108) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78)) * ((1 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 78) * ((-1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill4 (x : X) (hx : x ∈ solid) (eq : L 4 x = rhs 4) :
    x ∈ body (quad 4) := by
  have h0 := feasible hx 0
  have h5 := feasible hx 5
  have h8 := feasible hx 8
  have h3 := feasible hx 3
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h0 h5 h8 h3
  by_cases h : 0 ≤ 1 - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)
  ·
    refine blend (quad 4) 0 1 2 x (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) ((0 + 0 + (1) * x 2 + 2) / 1)
      (by linarith only [h5]) (by linarith only [h0]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) * ((1 : ℤ) : ℝ) +
        (1 - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)) * ((-5 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 1) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) * ((4 : ℤ) : ℝ) +
        (1 - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)) * ((6 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 1) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) * ((-2 : ℤ) : ℝ) +
        (1 - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 26) - ((0 + 0 + (1) * x 2 + 2) / 1)) * ((-2 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 1) * ((-1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 4) 0 3 2 x (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78)
      (by linarith only [h8]) (by linarith only [h3]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) * ((1 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78)) * ((13 : ℤ) : ℝ) +
        (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) * ((4 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78)) * ((13 : ℤ) : ℝ) +
        (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78) * ((13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) * ((-2 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 108) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78)) * ((1 : ℤ) : ℝ) +
        (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 78) * ((-1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill5 (x : X) (hx : x ∈ solid) (eq : L 5 x = rhs 5) :
    x ∈ body (quad 5) := by
  have h0 := feasible hx 0
  have h2 := feasible hx 2
  have h9 := feasible hx 9
  have h4 := feasible hx 4
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h0 h2 h9 h4
  by_cases h : 0 ≤ 1 - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)
  ·
    refine blend (quad 5) 0 1 2 x (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) ((0 + 0 + (1) * x 2 + 2) / 3)
      (by linarith only [h2]) (by linarith only [h0]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) * ((-5 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)) * ((-1 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 3) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) * ((6 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)) * ((-4 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 3) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) * ((-2 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 26) - ((0 + 0 + (1) * x 2 + 2) / 3)) * ((-2 : ℤ) : ℝ) +
        ((0 + 0 + (1) * x 2 + 2) / 3) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 5) 0 3 2 x (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104)
      (by linarith only [h9]) (by linarith only [h4]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) * ((-5 : ℤ) : ℝ) +
        (1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104)) * ((-13 : ℤ) : ℝ) +
        (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) * ((6 : ℤ) : ℝ) +
        (1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104)) * ((13 : ℤ) : ℝ) +
        (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104) * ((-13 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) * ((-2 : ℤ) : ℝ) +
        (1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 44) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104)) * ((-1 : ℤ) : ℝ) +
        (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 104) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill6 (x : X) (hx : x ∈ solid) (eq : L 6 x = rhs 6) :
    x ∈ body (quad 6) := by
  have h2 := feasible hx 2
  have h7 := feasible hx 7
  have h1 := feasible hx 1
  have h9 := feasible hx 9
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h2 h7 h1 h9
  by_cases h : 0 ≤ 1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36)
  ·
    refine blend (quad 6) 0 1 2 x (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36)
      (by linarith only [h7]) (by linarith only [h2]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) * ((-13 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36)) * ((13 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) * ((-13 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36)) * ((-13 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36) * ((-10 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) * ((1 : ℤ) : ℝ) +
        (1 - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 52) - (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36)) * ((-1 : ℤ) : ℝ) +
        (((1) * x 0 + (3) * x 1 + (13) * x 2 + 39) / 36) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 6) 0 3 2 x ((0 + 0 + (-1) * x 2 + 2) / 1) (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)
      (by linarith only [h1]) (by linarith only [h9]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = ((0 + 0 + (-1) * x 2 + 2) / 1) * ((-13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 1) - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)) * ((-8 : ℤ) : ℝ) +
        (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26) * ((1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = ((0 + 0 + (-1) * x 2 + 2) / 1) * ((-13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 1) - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)) * ((-11 : ℤ) : ℝ) +
        (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26) * ((-10 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = ((0 + 0 + (-1) * x 2 + 2) / 1) * ((1 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 1) - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26)) * ((2 : ℤ) : ℝ) +
        (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 26) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill7 (x : X) (hx : x ∈ solid) (eq : L 7 x = rhs 7) :
    x ∈ body (quad 7) := by
  have h3 := feasible hx 3
  have h8 := feasible hx 8
  have h1 := feasible hx 1
  have h6 := feasible hx 6
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h3 h8 h1 h6
  by_cases h : 0 ≤ 1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55)
  ·
    refine blend (quad 7) 0 1 2 x (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55)
      (by linarith only [h8]) (by linarith only [h3]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) * ((13 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55)) * ((13 : ℤ) : ℝ) +
        (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55) * ((8 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) * ((-13 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55)) * ((13 : ℤ) : ℝ) +
        (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55) * ((11 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) * ((-1 : ℤ) : ℝ) +
        (1 - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 260) - (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55)) * ((1 : ℤ) : ℝ) +
        (((-5) * x 0 + (-2) * x 1 + (26) * x 2 + 65) / 55) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 7) 0 3 2 x ((0 + 0 + (-1) * x 2 + 2) / 3) (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)
      (by linarith only [h1]) (by linarith only [h6]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = ((0 + 0 + (-1) * x 2 + 2) / 3) * ((13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 3) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)) * ((1 : ℤ) : ℝ) +
        (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182) * ((8 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = ((0 + 0 + (-1) * x 2 + 2) / 3) * ((-13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 3) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)) * ((-10 : ℤ) : ℝ) +
        (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182) * ((11 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = ((0 + 0 + (-1) * x 2 + 2) / 3) * ((-1 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 3) - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182)) * ((2 : ℤ) : ℝ) +
        (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 182) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill8 (x : X) (hx : x ∈ solid) (eq : L 8 x = rhs 8) :
    x ∈ body (quad 8) := by
  have h4 := feasible hx 4
  have h9 := feasible hx 9
  have h1 := feasible hx 1
  have h7 := feasible hx 7
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h4 h9 h1 h7
  by_cases h : 0 ≤ 1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36)
  ·
    refine blend (quad 8) 0 1 2 x (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36)
      (by linarith only [h9]) (by linarith only [h4]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) * ((13 : ℤ) : ℝ) +
        (1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36)) * ((-13 : ℤ) : ℝ) +
        (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36) * ((-1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) * ((13 : ℤ) : ℝ) +
        (1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36)) * ((13 : ℤ) : ℝ) +
        (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36) * ((10 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) * ((1 : ℤ) : ℝ) +
        (1 - (((3) * x 0 + (-1) * x 1 + (-13) * x 2 + 39) / 52) - (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36)) * ((-1 : ℤ) : ℝ) +
        (((-1) * x 0 + (-3) * x 1 + (13) * x 2 + 39) / 36) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 8) 0 3 2 x ((0 + 0 + (-1) * x 2 + 2) / 1) (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26)
      (by linarith only [h1]) (by linarith only [h7]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = ((0 + 0 + (-1) * x 2 + 2) / 1) * ((13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 1) - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26)) * ((8 : ℤ) : ℝ) +
        (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) * ((-1 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = ((0 + 0 + (-1) * x 2 + 2) / 1) * ((13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 1) - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26)) * ((11 : ℤ) : ℝ) +
        (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) * ((10 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = ((0 + 0 + (-1) * x 2 + 2) / 1) * ((1 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 1) - (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26)) * ((2 : ℤ) : ℝ) +
        (((-3) * x 0 + (1) * x 1 + (-13) * x 2 + 39) / 26) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]

theorem fill9 (x : X) (hx : x ∈ solid) (eq : L 9 x = rhs 9) :
    x ∈ body (quad 9) := by
  have h5 := feasible hx 5
  have h6 := feasible hx 6
  have h1 := feasible hx 1
  have h8 := feasible hx 8
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5,pl6,pl7,pl8,pl9] at eq h5 h6 h1 h8
  by_cases h : 0 ≤ 1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55)
  ·
    refine blend (quad 9) 0 1 2 x (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55)
      (by linarith only [h6]) (by linarith only [h5]) h ?_
    funext k
    fin_cases k
    · change x 0 = (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) * ((-13 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55)) * ((-13 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55) * ((-8 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) * ((13 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55)) * ((-13 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55) * ((-11 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) * ((-1 : ℤ) : ℝ) +
        (1 - (((-1) * x 0 + (9) * x 1 + (-13) * x 2 + 117) / 260) - (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55)) * ((1 : ℤ) : ℝ) +
        (((5) * x 0 + (2) * x 1 + (26) * x 2 + 65) / 55) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
  ·
    refine blend (quad 9) 0 3 2 x ((0 + 0 + (-1) * x 2 + 2) / 3) (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182)
      (by linarith only [h1]) (by linarith only [h8]) (by linarith only [eq,h]) ?_
    funext k
    fin_cases k
    · change x 0 = ((0 + 0 + (-1) * x 2 + 2) / 3) * ((-13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 3) - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182)) * ((-1 : ℤ) : ℝ) +
        (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) * ((-8 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 1 = ((0 + 0 + (-1) * x 2 + 2) / 3) * ((13 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 3) - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182)) * ((10 : ℤ) : ℝ) +
        (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) * ((-11 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
    · change x 2 = ((0 + 0 + (-1) * x 2 + 2) / 3) * ((-1 : ℤ) : ℝ) +
        (1 - ((0 + 0 + (-1) * x 2 + 2) / 3) - (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182)) * ((2 : ℤ) : ℝ) +
        (((1) * x 0 + (-9) * x 1 + (-13) * x 2 + 117) / 182) * ((2 : ℤ) : ℝ)
      norm_num
      linarith only [eq]
end
end PolyHex.Prescribed.Unnumbered.Warp
