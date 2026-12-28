import QuadPanel
import QuadDiagonal

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X}

theorem tune (N U : Covector) (l : 0 < U (b-p)) (n : U (d-p) < 0)
    {y w} (h : y = b ∨ y = d) (g : w = b ∨ w = d) :
    ∃ t : ℝ, 0 ≤ (N + t • U) (y-p) ∧ (N + t • U) (w-p) ≤ 0 := by
  let u := -N (b-p) / U (b-p)
  let v := -N (d-p) / U (d-p)
  have f (t : ℝ) : (N + t • U) (b-p) = (t-u)*U (b-p) := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sub_mul,
      show u * U (b-p) = -N (b-p) from div_mul_cancel₀ _ l.ne']
    ring
  have e (t : ℝ) : (N + t • U) (d-p) = (t-v)*U (d-p) := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sub_mul,
      show v * U (d-p) = -N (d-p) from div_mul_cancel₀ _ n.ne]
    ring
  rcases h with rfl|rfl <;> rcases g with rfl|rfl
  · exact ⟨u,by simp [f]⟩
  · exact ⟨max u v,by rw [f]; exact mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) l.le,
      by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_max_right _ _)) n.le⟩
  · refine ⟨min u v,?_,?_⟩
    · rw [e]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (min_le_right _ _)) n.le
    rw [f]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_left _ _)) l.le
  exact ⟨v,by simp [e]⟩

theorem Across.pick (m : Across p a b c d) {x y v w : X}
    (i : x = a ∨ x = c) (j : y = b ∨ y = d) (k : v = a ∨ v = c) (l : w = b ∨ w = d) :
    ∃ M : Covector, 0 < M ((a-p)+(c-p)) ∧ 0 ≤ M (x-p) ∧ 0 ≤ M (y-p) ∧
      M (v-p) ≤ 0 ∧ M (w-p) ≤ 0 := by
  obtain ⟨⟨U,h,t,o,f⟩,r⟩ := m
  obtain ⟨N,u,g,z,q⟩ : ∃ N : Covector, 0 ≤ N (a-p) ∧ 0 ≤ N (c-p) ∧
      N (a-p) + N (c-p) = 1 ∧ N (v-p) = 0 := by
    rcases k with e|e
    · obtain ⟨N,m,n⟩ := r 0 1
      exact ⟨N,by simp [m,n,e]⟩
    obtain ⟨N,m,n⟩ := r 1 0
    exact ⟨N,by simp [m,n,e]⟩
  obtain ⟨α,s,b'⟩ := tune N U o f j l
  have a1 : (N + α • U) (a-p) = N (a-p) := by simp [h]
  have c1 : (N + α • U) (c-p) = N (c-p) := by simp [t]
  refine ⟨_,?_,?_,s,?_,b'⟩
  · rw [map_add,a1,c1,z]
    exact zero_lt_one
  · rcases i with e|e
    · rw [e,a1]; exact u
    rw [e,c1]; exact g
  apply le_of_eq
  rcases k with e|e
  · rw [e,a1,← e,q]
  rw [e,c1,← e,q]

theorem RingAt.facing (r : RingAt B p a b c d) (m : Across p a b c d)
    (s : Surface K B) (hp : ListedPoint B p) : FacingPlanes B p := by
  refine ⟨(a-p)+(c-p),?_⟩
  intro u hu i v hv j
  obtain ⟨x,y,g,h,t,f,a'⟩ := r.order s hp hu i
  obtain ⟨z,w,k,l,q,e,b'⟩ := r.order s hp hv j
  obtain ⟨L,n,lx,ly,lz,lw⟩ := m.pick g h k l
  refine ⟨L,n,panel_side s hu f a' t L lx ly,?_⟩
  have g' := panel_side s hv e b' q (-L) (neg_nonneg.mpr lz) (neg_nonneg.mpr lw)
  exact fun i => neg_le_neg_iff.mp (g' i)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
