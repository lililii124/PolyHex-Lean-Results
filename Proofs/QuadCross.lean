import QuadRing

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X}

theorem Linked.outside (h : Linked B p a d) (s : Surface K B) (n : b ≠ d)
    {v} (m : v ∈ B) (l : Spoke v p a) (t : Spoke v p b) (r : a ≠ b) :
    d ∉ body v := by
  intro w
  obtain ⟨u,f,k,i,j⟩ := h
  have e := spokes_unique s k m i j u l.ends.2 w
  subst f
  obtain ⟨_,_,_,z⟩ := second_spoke (s.strict _ m) l
  exact n ((z _ r t).trans (z _ u j).symm)

theorem short_pair {S : Set X} (cv : Convex ℝ S) (x : p ∈ S) (m : a ∈ S)
    {v : ℝ} (h : 0 ≤ v) (g : v ≤ 1) : p + v • (a-p) ∈ S := by
  rw [show p + v • (a-p) = (1-v) • p + v • a by
    ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring]
  exact cv x m (sub_nonneg.mpr g) h (sub_add_cancel _ _)

theorem cross_ray {S T : Set X} (l : Convex ℝ S) (r : Convex ℝ T)
    (e : IsExtreme ℝ T (T ∩ S)) (m : p ∈ S) (n : p ∈ T)
    (i : a ∈ S) (j : b ∈ S) (k : c ∈ T) (u : d ∈ T)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (d-p) + z • (c-p) = x • (a-p) + y • (b-p)) : d ∈ S := by
  let t := (x+y+z+2)⁻¹
  have pos : 0 < x+y+z+2 := by linarith
  have lo : 0 < t := inv_pos.mpr pos
  have hi : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have upper (v) (f : v ≤ x+y+z+2) : t*v ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left f lo.le).trans_eq (inv_mul_cancel₀ pos.ne')
  have ia := short_pair l m i (mul_nonneg lo.le hx) (upper x (by linarith))
  have ib := short_pair l m j (mul_nonneg lo.le hy) (upper y (by linarith))
  have ic := short_pair r n k (mul_nonneg lo.le hz) (upper z (by linarith))
  have line : p + t • (d-p) ∈ openSegment ℝ p d := by
    refine ⟨1-t,t,sub_pos.mpr hi,lo,sub_add_cancel _ _,?_⟩
    ext f
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have id' := r.openSegment_subset n u line
  have w := l ia ib (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 + 1/2 = 1 by norm_num)
  have eq : (1/2:ℝ) • (p + (t*x) • (a-p)) + (1/2:ℝ) • (p + (t*y) • (b-p)) =
      (1/2:ℝ) • (p + t • (d-p)) + (1/2:ℝ) • (p + (t*z) • (c-p)) := by
    rw [← smul_add,← smul_add,add_add_add_comm p _ p,add_add_add_comm p (t • (d-p)) p,
      mul_smul,mul_smul,mul_smul,← smul_add,← smul_add,h]
  rw [eq] at w
  have mid : (1/2:ℝ) • (p + t • (d-p)) + (1/2:ℝ) • (p + (t*z) • (c-p)) ∈
      openSegment ℝ (p + t • (d-p)) (p + (t*z) • (c-p)) :=
    ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
  have t' := (e.2 id' ic ⟨r.openSegment_subset id' ic mid,w⟩ mid).1
  exact (e.2 n u t' line).2.2

theorem no_cross (s : Surface K B) (l : Linked B p a b) (r : Linked B p c d)
    (g : Linked B p a d) (ne : b ≠ d) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (d-p) + z • (c-p) ≠ x • (a-p) + y • (b-p) := by
  obtain ⟨u,v,m,va,vb⟩ := l
  obtain ⟨_,w,n,wc,wd⟩ := r
  obtain ⟨A,rfl⟩ := (s.strict _ m).exists_quad
  obtain ⟨D,rfl⟩ := (s.strict _ n).exists_quad
  have out := g.outside s ne m va vb u
  have diff : D.v ≠ A.v := fun k => out (k ▸ wd.ends.2)
  have e := ((contact_iff D (D.convex.inter A.convex)).mp (s.meet _ n _ m diff)).1
  exact fun h => out (cross_ray A.convex D.convex e va.ends.1 wc.ends.1
    va.ends.2 vb.ends.2 wc.ends.2 wd.ends.2 hx hy hz h)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
