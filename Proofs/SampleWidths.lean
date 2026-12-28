import BoundaryCode
import RegisterWidths
import SampleMatrix

namespace PolyHex.Prescribed.Unnumbered.RatGeom

def trials (f : ℕ) := 2 * (8*f + (8*f)*(8*f)) + 1

theorem trial_count (f : ℕ) :
    2 * Fintype.card (CutGrid.Index f ⊕ CutGrid.Index f × CutGrid.Index f) + 1 = trials f := by
  simp only [CutGrid.Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,trials]
  ring

def budget (l : ℕ) := l + trials l + 4

theorem nat_bound (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem trials_mono {n m : ℕ} (h : n ≤ m) : trials n ≤ trials m := by
  have a := Nat.mul_le_mul_left 8 h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add a (Nat.mul_le_mul a a))) _

theorem small_nat {n b : ℕ} (h : n < b) : Scalar b (n:ℚ) :=
  ⟨n,h,Fits.natural (nat_bound n).le⟩

variable (w : HexInput)
local notation "b₀" => budget (bitLength w)

theorem original_width (i) : Vec b₀ (w.point i) := by
  intro j
  obtain ⟨p,q⟩ := Wire.digits w i j
  exact ⟨bitLength w,by unfold budget; omega,Fits.of_size p q⟩

theorem wall_width (i) : Plane (180*b₀) (wall w i) := by
  apply plane_width (by unfold budget; omega)
  intro k
  fin_cases k <;> exact original_width w _

theorem candidate_width (x) (h : x ∈ candidates w) : Vec (5400*b₀) x := by
  simp only [candidates,layer,List.mem_dedup,List.mem_flatMap,List.mem_singleton] at h
  obtain ⟨i,_,j,_,k,_,rfl⟩ := h
  exact (solve_width (wall_width w i) (wall_width w j) (wall_width w k)).widen (by omega)

theorem sample_width (x) (h : x ∈ inventory w) : Vec (5400*b₀) x := by
  rcases List.mem_append.mp (List.mem_dedup.mp h) with e|e
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact (original_width w i).widen (by omega)
  · exact candidate_width w x (List.mem_filter.mp e).1

theorem query_width (i j k) :
    Vec (17000*b₀) ((3:ℚ)⁻¹ • (point w i + point w j + point w k)) := by
  have p (a) := sample_width w (point w a) (List.get_mem (inventory w) a.val a.isLt)
  have g : Scalar b₀ (3:ℚ) := by
    simpa using (small_nat (n:=3) (b:=b₀) (by unfold budget; omega))
  exact (Vec.scale g.inv (((p i).plus (p j)).plus (p k))).widen (by omega)

theorem ray_width {n : ℕ} (h : n ≤ trials w.nf) : Vec (2*b₀) (ray n) := by
  have r : n < b₀ := by
    have t := trials_mono (Wire.nf w)
    unfold budget
    omega
  have d := small_nat r
  have t : Scalar b₀ (1:ℚ) := by
    simpa using (small_nat (n:=1) (b:=b₀) (by unfold budget; omega))
  intro j
  fin_cases j
  · exact t.widen (by omega)
  · exact d.widen (by omega)
  · change Scalar _ ((n:ℚ)^2)
    rw [sq]
    exact (d.mul d).widen (by omega)

theorem pick_bound {I : Type} [Fintype I] (f : I → Point) (n : ℕ) : pick f n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pick]
    split <;> omega

theorem aim_width (x) : Vec (2*b₀) (aim (wall w) x) := by
  apply ray_width
  rw [← trial_count]
  apply pick_bound

end PolyHex.Prescribed.Unnumbered.RatGeom
