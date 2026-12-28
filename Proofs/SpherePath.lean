import SphereChart
import AtlasCost

namespace PolyHex.Prescribed.Unnumbered.Radial
open Set Cubical Parity Singular
local infixl:65 " ⊕₂ " => addBit
variable {K : Set Cubical.X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_mem (x y : Cubical.X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    line x y t ∈ segment ℝ x y :=
  ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩

/-- The two triangles of a parameter square. The lower side contracts to a point. -/
theorem edge_potential (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1))
    (z : ↥(frontier K)) {δ : ℝ} {f : Cubical.X → Cubical.X → Bool}
    (hδ : 0 < δ) (hs : Dyadic.Symmetric f) (hc : Dyadic.ClosedAt f (frontier K) δ) :
    ∃ c : ℕ → Cubical.X → Bool, ∀ x y, segment ℝ x y ⊆ frontier K →
      z.val ∉ segment ℝ x y → ∃ N, ∀ n ≥ N, c n x ⊕₂ c n y = cost f n (line x y) := by
  obtain ⟨H,a,ends,cont⟩ := puncture e z
  refine ⟨fun n x => cost f n (H x),?_⟩
  intro x y sub avoidZ
  have hit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      line x y t ∈ frontier K ∧ line x y t ≠ z.val :=
    ⟨sub (line_mem x y ht),fun eq => avoidZ (eq ▸ line_mem x y ht)⟩
  have param (p : Cubical.X) (hp : p ∈ Δ) :
      p 1 ∈ Icc (0:ℝ) 1 ∧ p 2 ∈ Icc (0:ℝ) 1 ∧ p 1+p 2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h,u⟩ := hp
    exact ⟨⟨h 1,by linarith [h 0,h 2]⟩,⟨h 2,by linarith [h 0,h 1]⟩,
      ⟨add_nonneg (h 1) (h 2),by linarith [h 0]⟩⟩
  have lc : Continuous (line x y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have first := cont (fun p => line x y (p 2)) (fun p => p 1 + p 2)
    (lc.comp (continuous_apply 2)) ((continuous_apply 1).add (continuous_apply 2))
    (fun p hp => ⟨(hit (param p hp).2.1).1,(hit (param p hp).2.1).2,(param p hp).2.2⟩)
  have second := cont (fun p => line x y (p 1+p 2)) (fun p => p 1)
    (lc.comp ((continuous_apply 1).add (continuous_apply 2))) (continuous_apply 1)
    (fun p hp => ⟨(hit (param p hp).2.2).1,(hit (param p hp).2.2).2,(param p hp).1⟩)
  let s : Simplex (frontier K) := ⟨_,first.1,first.2⟩
  let t : Simplex (frontier K) := ⟨_,second.1,second.2⟩
  obtain ⟨L,l⟩ := simplex_eventually s hδ hs hc
  obtain ⟨R,r⟩ := simplex_eventually t hδ hs hc
  let diag := fun u => H (line x y u) u
  have ab : side s.map A B = H x := by
    funext u
    simp [side,s,line,A,B]
  have bc : EqOn (side s.map B C) (line x y) (Icc 0 1) := by
    intro u hu
    simpa [side,s,line,B,C] using (ends _ (hit hu).1 (hit hu).2).2
  have ca : side s.map C A = rev diag := by
    funext u
    simp [side,s,line,C,A,rev,diag]
  have de : side t.map A B = diag := by
    funext u
    simp [side,t,line,A,B,diag]
  have ef : side t.map B C = rev (H y) := by
    funext u
    simp [side,t,line,B,C,rev]
  have fd : EqOn (side t.map C A) (fun _ => a) (Icc 0 1) := by
    intro u hu
    have h := hit (show 1-u ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩)
    simpa [side,t,line,C,A] using (ends _ h.1 h.2).1
  refine ⟨max L R + 1,fun n hn => ?_⟩
  have v := l n (by omega)
  have w := r n (by omega)
  unfold rim at v w
  rw [ab,cost_congr _ _ bc,ca,cost_rev hs] at v
  rw [de,ef,cost_rev hs,cost_congr _ _ fd] at w
  have cz : cost f n (fun _ => a) = false := by
    cases n with
    | zero => omega
    | succ k => exact cost_const_succ _ _ _
  rw [cz] at w
  exact (by decide : ∀ x y b d : Bool,
    x ⊕₂ b ⊕₂ d = false → d ⊕₂ y ⊕₂ false = false → x ⊕₂ y = b) _ _ _ _ v w

end PolyHex.Prescribed.Unnumbered.Radial
