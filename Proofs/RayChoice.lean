import RationalGeometry

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Finset

def ray (a : ℕ) : Point := ![1,(a:ℚ),(a:ℚ)^2]

theorem two_roots (p : Point) {a b : ℕ} (ne : a ≠ b)
    (ha : dot p (ray a) = 0) (hb : dot p (ray b) = 0) :
    p 1 + (a + (b:ℚ)) * p 2 = 0 := by
  have n : (a:ℚ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  apply (mul_eq_zero.mp (show ((a:ℚ) - b) * (p 1 + (a + (b:ℚ))*p 2) = 0 from ?_)).resolve_left n
  simp [dot,ray] at ha hb
  linarith

def bad (p : Point) (k : ℕ) := (range k).filter fun a => p ≠ 0 ∧ dot p (ray a) = 0

theorem bad_count (p : Point) (k : ℕ) : (bad p k).card ≤ 2 := by
  by_contra! large
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp large
  obtain ⟨n,x⟩ := (mem_filter.mp ha).2
  have f := two_roots p ab x (mem_filter.mp hb).2.2
  have g := two_roots p ac x (mem_filter.mp hc).2.2
  have d : (b:ℚ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast bc)
  have h : p 2 = 0 := (mul_eq_zero.mp (show ((b:ℚ)-c) * p 2 = 0 by linarith)).resolve_left d
  have y : p 1 = 0 := by simpa [h] using f
  have z : p 0 = 0 := by simpa [dot,ray,h,y] using x
  apply n
  funext i
  fin_cases i
  · exact z
  · exact y
  · exact h

variable {I : Type} [Fintype I] (f : I → Point)

def check (a : ℕ) := decide (∀ i, f i ≠ 0 → dot (f i) (ray a) ≠ 0)

theorem possible : ∃ a < 2 * Fintype.card I + 1, check f a = true := by
  let k := 2 * Fintype.card I + 1
  let D := (univ : Finset I).biUnion fun i => bad (f i) k
  have lim : D.card ≤ 2 * Fintype.card I := by
    calc
      _ ≤ ∑ i, (bad (f i) k).card := card_biUnion_le
      _ ≤ ∑ _i : I, 2 := sum_le_sum fun _ _ => bad_count _ _
      _ = _ := by simp [Nat.mul_comm]
  have no : ¬range k ⊆ D := by
    intro sub
    have t := card_le_card sub
    rw [card_range] at t
    unfold k at t
    omega
  obtain ⟨a,h,b⟩ := not_subset.mp no
  refine ⟨a,mem_range.mp h,decide_eq_true ?_⟩
  intro i n e
  exact b (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨h,n,e⟩⟩)

def pick : ℕ → ℕ
  | 0 => 0
  | n+1 => if check f n then n else pick n

theorem found (n : ℕ) (h : ∃ a < n, check f a = true) : check f (pick f n) = true := by
  induction n with
  | zero => obtain ⟨a,p,_⟩ := h;omega
  | succ n ih =>
    rw [pick]
    split
    · assumption
    · rename_i hn
      obtain ⟨a,t,u⟩ := h
      have ne : a ≠ n := fun e => hn (e ▸ u)
      exact ih ⟨a,by omega,u⟩

def direction := ray (pick f (2 * Fintype.card I + 1))

theorem detects (i) (e : dot (f i) (direction f) = 0) : f i = 0 := by
  have h := of_decide_eq_true (found f _ (possible f))
  exact by_contra fun n => h i n e

end PolyHex.Prescribed.Unnumbered.RatGeom
