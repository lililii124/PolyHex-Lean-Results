import NormalizedFan
import OrderedPyramids

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical SJ Frame
open SJ.Volume (Separated admissible firstTet)
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {η : ℝ} {z : Zoom}

theorem reordered {p : FourNodes} (h : Separated η p) (r : Reading) :
    Separated η (p ∘ readAt r) := by
  have cycle : ∀ (s : Reading) (j : Fin 4), ∃ k : Fin 4,
      (readAt s j = k ∧ readAt s (j+1) = k+1 ∧ readAt s (j+2) = k+2) ∨
      (readAt s (j+2) = k ∧ readAt s (j+1) = k+1 ∧ readAt s j = k+2) := by decide
  intro j
  obtain ⟨k,⟨a,b,c⟩|⟨a,b,c⟩⟩ := cycle r j
  · simp only [Function.comp_apply,a,b,c]
    exact h k
  · simp only [Function.comp_apply,a,b,c]
    rw [Volume.reverse]
    exact h k

theorem zoom_sum (s t : ℝ) (x y : X) (h : s+t = 1) :
    s • z.apply x + t • z.apply y = z.apply (s • x + t • y) := by
  rw [Zoom.apply,Zoom.apply,Zoom.apply,smul_comm s,smul_comm t,← smul_add,
    smul_sub,smul_sub,sub_add_sub_comm,← add_smul,h,one_smul]

theorem Normalized.allow (n : Normalized η Q z) (i : Fin F) (r : Reading) (a : X)
    {w : Fin 4 → ℝ} (b : Balanced (orderedBase (Q.quad i) r a) w) :
    (z.apply ∘ ((Q.quad i).v ∘ readAt r),w) ∈ admissible η := by
  let v := (Q.quad i).v ∘ readAt r
  have eq : w 0 • v 0 + w 2 • v 2 = w 1 • v 1 + w 3 • v 3 := by
    funext j
    simpa only [Pi.add_apply,Pi.smul_apply,RealWeights.lift_coord] using
      congrFun b.diagonal j.castSucc
  refine ⟨⟨?_,fun j => (b.positive j).le,?_⟩,reordered (n i).2 r,b.even_sum,b.odd_sum,?_⟩
  · change z.apply ∘ v ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (n i).1 (readAt r j)
  · intro j
    change w j ≤ 1
    have h := b.positive
    fin_cases j <;> simp <;> linarith [b.even_sum,b.odd_sum,h 0,h 1,h 2,h 3]
  · change w 0 • z.apply (v 0) + w 2 • z.apply (v 2) =
      w 1 • z.apply (v 1) + w 3 • z.apply (v 3)
    rw [zoom_sum _ _ _ _ b.even_sum,zoom_sum _ _ _ _ b.odd_sum,eq]

structure Initial (η : ℝ) (T : Set FourNodes) (W : Set ℝ) : Prop where
  tets : Tets T
  scalars : Scalars W
  unit : (1:ℝ) ∈ W
  controls : ∀ p w, (p,w) ∈ admissible η → firstTet p ∈ T ∧ ∀ i, w i ∈ W

variable {T : Set FourNodes} {W : Set ℝ}

theorem Initial.weights (h : Initial η T W) (n : Normalized η Q z)
    (i : Fin F) (r : Reading) (a : X) {w : Fin 4 → ℝ}
    (b : Balanced (orderedBase (Q.quad i) r a) w) :
    (∀ j, apexWeight w 1 j ∈ W) ∧
    z.apply ∘ framePart (orderedBase (Q.quad i) r z.origin) ∈ T := by
  obtain ⟨t,m⟩ := h.controls _ _ (n.allow i r a b)
  constructor
  · intro j
    fin_cases j
    · exact m 0
    · exact m 1
    · exact m 2
    · exact m 3
    · exact h.unit
  · have e : z.apply ∘ framePart (orderedBase (Q.quad i) r z.origin) =
        firstTet (z.apply ∘ ((Q.quad i).v ∘ readAt r)) := by
      funext j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · change z.apply z.origin = 0
        rw [Zoom.apply,sub_self,smul_zero]
    exact e.symm ▸ t

end PolyHex.Prescribed.Unnumbered.Pairing
