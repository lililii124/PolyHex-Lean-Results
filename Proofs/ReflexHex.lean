import CompatibleSize
import SphereCubification

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem reflex_hex_of_tets (tets : ReflexTetTarget) : ReflexHexTarget := by
  obtain ⟨a,ha,h⟩ := tets
  refine ⟨385568*a,Nat.mul_pos (by decide) ha,?_⟩
  intro K B d s p
  obtain ⟨_,T,t,b⟩ := h K B d s
  obtain ⟨C,m,bound,_⟩ := size_from_tets d s p t
  rw [Nat.mul_assoc]
  exact ⟨C,m,bound.trans (Nat.mul_le_mul_left _ b)⟩

theorem kernel_reflex_bound (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * (B.card + reflexCount K B ^ 2) := by
  obtain ⟨C,m,b,_⟩ := kernel_even_bound d s ker even
  exact ⟨C,m,b.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩

theorem sphere_reflex_of_tets (t : ReflexTetTarget) :
    ∃ b : ℕ, 0 < b ∧ ∀ K B, Domain K → Surface K B →
      Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : X) 1)) → B.card % 2 = 0 →
      ∃ C, Mesh K B C ∧ C.card ≤ b * (B.card + reflexCount K B ^ 2) := by
  obtain ⟨b,hb,all⟩ := reflex_hex_of_tets t
  exact ⟨b,hb,fun _ _ d s e even => all _ _ d s (sphere_surface_cycles d s e even)⟩

theorem locally_convex_not_reflex (e : Set X)
    (local_cv : ∀ x y, x ≠ y → e = {x,y} →
      ∃ r : ℝ, 0 < r ∧ Convex ℝ (K ∩ Metric.ball ((1/2:ℝ) • (x+y)) r)) : ¬ Reflex K e := by
  rintro ⟨x,y,ne,h,s,hs,bad⟩
  obtain ⟨r,hr,cv⟩ := local_cv x y ne h
  let m := (1/2:ℝ) • (x+y)
  apply convex_no_reflex cv e
  refine ⟨x,y,ne,h,min s r,lt_min hs hr,fun q hq small => ?_⟩
  have eq : crossSection (K ∩ Metric.ball m r) x y q = crossSection K x y q := by
    ext z
    exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,
      Metric.ball_subset_ball (small.trans (min_le_right _ _)) k.2.1⟩,k.2⟩⟩
  rw [eq]
  exact bad q hq (small.trans (min_le_left _ _))
namespace Aperture
variable {v : X} {U : Set X}

/-- The open sector contains opposite directions in the normal plane.
    The exterior can also be approached in that plane, excluding a full disk. -/
def WiderThanPi (K : Set X) (x y : X) : Prop :=
  let m := (1/2:ℝ) • (x+y)
  (∀ s : ℝ, 0 < s → ∃ z ∈ Metric.ball m s, (∑ j, (y j - x j)*(z j-m j)) = 0 ∧ z ∉ K) ∧
  ∃ w : X, w ≠ 0 ∧ (∑ j, (y j-x j)*w j) = 0 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      m + t • w ∈ interior K ∧ m - t • w ∈ interior K

/- Adapted from the local two-side argument in v1.2.0 WedgeKernel.
   Retain the actual side, rather than just a visibility neighborhood. -/
private theorem open_inside {A : Set X} (cl : IsClosed K) (pc : IsPreconnected A)
    (away : ∀ x ∈ A, x ∉ frontier K) (hit : (A ∩ K).Nonempty) : A ⊆ K := by
  have step : A ∩ K ⊆ interior K := by
    intro x hx
    by_contra no
    exact away x hx.1 ⟨subset_closure hx.2,no⟩
  have cover : A ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl (step ⟨hx,h⟩)
    · exact Or.inr h
  have meet : (A ∩ interior K).Nonempty := hit.mono (subset_inter inter_subset_left step)
  exact (IsPreconnected.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
    (disjoint_left.mpr (fun _ hi ho => ho (interior_subset hi))) cover meet pc).trans
    interior_subset

private theorem above_plane (L : X →ₗ[ℝ] ℝ) {c : ℝ} {y z x : X}
    (hy : c ≤ L y) (hz : c < L z) (line : x ∈ openSegment ℝ y z) : c < L x := by
  obtain ⟨a,b,ha,hb,eq,rfl⟩ := line
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    c = a * c + b * c := by rw [← add_mul,eq,one_mul]
    _ < _ := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy ha.le)
      (mul_lt_mul_of_pos_left hz hb)

private theorem below_plane (L : X →ₗ[ℝ] ℝ) {c : ℝ} {y z x : X}
    (hy : L y ≤ c) (hz : L z < c) (line : x ∈ openSegment ℝ y z) : L x < c :=
  neg_lt_neg_iff.mp (above_plane (-L) (neg_le_neg hy) (neg_lt_neg hz) line)

/-- Near a convex or reflex edge, the boundary is confined to two
    half-planes meeting on their common line. Coincident planes are allowed. -/
private theorem classify (d : Domain K) (o : IsOpen U) (m : v ∈ U) (bv : v ∈ frontier K)
    (L M : X →ₗ[ℝ] ℝ) (both : ∃ w, L w < 0 ∧ M w < 0)
    (skin : ∀ x ∈ U ∩ frontier K,
      (L x = L v ∧ M v ≤ M x) ∨ (M x = M v ∧ L v ≤ L x)) :
    ∃ r : ℝ, 0 < r ∧ (Convex ℝ (K ∩ Metric.ball v r) ∨
      ((∀ x ∈ Metric.ball v r, x ∈ K ↔ L x ≤ L v ∨ M x ≤ M v) ∧
        ∀ x ∈ Metric.ball v r, (L x < L v ∨ M x < M v) → x ∈ interior K)) := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp o v m
  let B := Metric.ball v r
  have op : IsOpen B := Metric.isOpen_ball
  have mb : v ∈ B := Metric.mem_ball_self hr
  have cb : Convex ℝ B := by
    have h := (normSeminorm ℝ X).convex_ball v r
    rw [ball_normSeminorm] at h
    exact h
  let P := B ∩ ({x | L v < L x} ∩ {x | M v < M x})
  let N := B ∩ ({x | L x < L v} ∪ {x | M x < M v})
  let W := B ∩ ({x | L x < L v} ∩ {x | M x < M v})
  have l := L.continuous_of_finiteDimensional
  have g := M.continuous_of_finiteDimensional
  have wo : IsOpen W := op.inter
    ((isOpen_lt l continuous_const).inter (isOpen_lt g continuous_const))
  obtain ⟨w,hl,hm⟩ := both
  have pv : v ∈ closure P := by
    have high : openSegment ℝ v (v-w) ⊆ {x | L v < L x} ∩ {x | M v < M x} := by
      intro x hx
      have hp : L v < L (v-w) := by
        rw [map_sub,lt_sub_iff_add_lt]
        exact add_lt_of_neg_right _ hl
      have hq : M v < M (v-w) := by
        rw [map_sub,lt_sub_iff_add_lt]
        exact add_lt_of_neg_right _ hm
      exact ⟨above_plane L le_rfl hp hx,above_plane M le_rfl hq hx⟩
    exact op.inter_closure ⟨mb,closure_mono high
      (segment_subset_closure_openSegment (left_mem_segment ℝ v (v-w)))⟩
  have wv : v ∈ closure W := by
    have low : openSegment ℝ v (v+w) ⊆ {x | L x < L v} ∩ {x | M x < M v} := by
      intro x hx
      exact ⟨below_plane L le_rfl (by rw [map_add]; exact add_lt_of_neg_right _ hl) hx,
        below_plane M le_rfl (by rw [map_add]; exact add_lt_of_neg_right _ hm) hx⟩
    exact op.inter_closure ⟨mb,closure_mono low
      (segment_subset_closure_openSegment (left_mem_segment ℝ v (v+w)))⟩
  have pc : IsPreconnected P := (cb.inter ((convex_halfSpace_gt L.isLinear (L v)).inter
    (convex_halfSpace_gt M.isLinear (M v)))).isPreconnected
  have nc : IsPreconnected N := by
    obtain ⟨a,ha,al,am⟩ := Set.Nonempty.of_closure (show (closure W).Nonempty from ⟨v,wv⟩)
    unfold N
    rw [inter_union_distrib_left]
    exact IsPreconnected.union a ⟨ha,al⟩ ⟨ha,am⟩
      (cb.inter (convex_halfSpace_lt L.isLinear _)).isPreconnected
      (cb.inter (convex_halfSpace_lt M.isLinear _)).isPreconnected
  have pa : ∀ x ∈ P, x ∉ frontier K := by
    rintro x ⟨hx,lp,mp⟩ bd
    rcases skin x ⟨sub hx,bd⟩ with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact (ne_of_lt lp) eq.symm
    · exact (ne_of_lt mp) eq.symm
  have na : ∀ x ∈ N, x ∉ frontier K := by
    rintro x ⟨hx,lt⟩ bd
    rcases skin x ⟨sub hx,bd⟩ with ⟨eq,le⟩ | ⟨eq,le⟩
    · exact lt.elim (not_lt.mpr eq.ge) (not_lt.mpr le)
    · exact lt.elim (not_lt.mpr le) (not_lt.mpr eq.ge)
  have toP : ∀ y ∈ B, y ∉ N → ∀ z ∈ P, openSegment ℝ y z ⊆ P := by
    rintro y hy miss z ⟨hz,lp,mp⟩ x line
    have ly : L v ≤ L y := le_of_not_gt (fun h => miss ⟨hy,Or.inl h⟩)
    have my : M v ≤ M y := le_of_not_gt (fun h => miss ⟨hy,Or.inr h⟩)
    exact ⟨cb.openSegment_subset hy hz line,
      above_plane L ly lp line,above_plane M my mp line⟩
  have toN : ∀ y ∈ B, y ∉ P → ∀ z ∈ W, openSegment ℝ y z ⊆ N := by
    rintro y hy miss z ⟨hz,ln,mn⟩ x line
    refine ⟨cb.openSegment_subset hy hz line,?_⟩
    by_cases ly : L y ≤ L v
    · exact Or.inl (below_plane L ly ln line)
    · have my : M y ≤ M v :=
        le_of_not_gt (fun h => miss ⟨hy,lt_of_not_ge ly,h⟩)
      exact Or.inr (below_plane M my mn line)

  have cl := d.compact.isClosed
  have bridge {A : Set X} {y z : X} (h : openSegment ℝ y z ⊆ A) :
      segment ℝ y z ⊆ closure A :=
    segment_subset_closure_openSegment.trans (closure_mono h)
  refine ⟨r,hr,?_⟩
  by_cases p : (P ∩ K).Nonempty
  · have kp := closure_minimal (open_inside cl pc pa p) cl
    obtain ⟨a,ha,_⟩ := p
    have outside : ¬(N ∩ K).Nonempty := by
      intro q
      have kn := open_inside cl nc na q
      have all : B ⊆ K := by
        intro x hx
        by_cases hn : x ∈ N
        · exact kn hn
        · exact kp (bridge (toP x hx hn a ha) (left_mem_segment ℝ x a))
      exact bv.2 (interior_maximal all op mb)
    left
    have eq : K ∩ B = B ∩ ({x | L v ≤ L x} ∩ {x | M v ≤ M x}) := by
      ext x
      constructor
      · rintro ⟨km,bm⟩
        refine ⟨bm,?_,?_⟩
        · exact le_of_not_gt (a:=L v) (b:=L x) fun e => outside ⟨x,⟨bm,Or.inl e⟩,km⟩
        · exact le_of_not_gt (a:=M v) (b:=M x) fun e => outside ⟨x,⟨bm,Or.inr e⟩,km⟩
      · rintro ⟨bm,t,u⟩
        have h : x ∉ N := fun e => e.2.elim (not_lt.mpr (show L v ≤ L x from t)) (not_lt.mpr (show M v ≤ M x from u))
        exact ⟨kp (bridge (toP x bm h a ha) (left_mem_segment ℝ x a)),bm⟩
    change Convex ℝ (K ∩ B)
    rw [eq]
    exact cb.inter ((convex_halfSpace_ge L.isLinear _).inter (convex_halfSpace_ge M.isLinear _))
  · have solid : v ∈ closure (interior K) := d.solid.symm ▸ cl.frontier_subset bv
    obtain ⟨x,hx,hi⟩ := mem_closure_iff.mp solid B op mb
    obtain ⟨a,ha⟩ := Set.Nonempty.of_closure (show (closure W).Nonempty from ⟨v,wv⟩)
    have nx := toN x hx (fun hp => p ⟨x,hp,interior_subset hi⟩) a ha
    have xn := bridge nx (left_mem_segment ℝ x a)
    obtain ⟨b,bi,bn⟩ := mem_closure_iff.mp xn (interior K) isOpen_interior hi
    have kn := closure_minimal (open_inside cl nc na ⟨b,bn,interior_subset bi⟩) cl
    right
    refine ⟨fun z hz => ⟨fun zk => ?_,fun col => ?_⟩,fun z hz ze => ?_⟩
    · by_cases e : L z ≤ L v
      · exact Or.inl e
      · exact Or.inr (le_of_not_gt fun h => p ⟨z,⟨hz,lt_of_not_ge e,h⟩,zk⟩)
    · have out : z ∉ P := fun j => col.elim (not_le.mpr j.2.1) (not_le.mpr j.2.2)
      exact kn (bridge (toN z hz out a ha) (left_mem_segment ℝ z a))
    · exact by_contra fun h => na z ⟨hz,ze⟩ ⟨subset_closure (kn (subset_closure ⟨hz,ze⟩)),h⟩

private theorem edge_fold {x y : X} (s : Surface K B) (e : Edge B {x,y}) (n : x ≠ y)
    (v : X) (eq : v = (1/2:ℝ) • (x+y)) :
    v ∈ frontier K ∧ ∃ U : Set X, IsOpen U ∧ v ∈ U ∧ ∃ L M : X →ₗ[ℝ] ℝ,
      (∃ w, L w < 0 ∧ M w < 0) ∧ OnFold (U ∩ frontier K) v L M := by
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨a,_,h⟩ := Finset.mem_map.mp ((l.edges _).mp e)
  change ({(Q.edges a).1,(Q.edges a).2} : Set X) = {x,y} at h
  have op : v ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2 := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rcases Set.pair_eq_pair_iff.mp h with c|c
    · rw [eq,c.1,c.2,smul_add]
    · rw [eq,c.1,c.2,smul_add,add_comm]
  have nov (f i) : (Q.quad f).v i ≠ v := by
    intro bad
    have hits : (Q.quad f).v i ∈ Q.edge a := bad.symm ▸ openSegment_subset_segment ℝ _ _ op
    have hn := Q.corner_on_edge f i a hits
    change (Q.quad f).v i ∈ ({(Q.edges a).1,(Q.edges a).2} : Set X) at hn
    rw [h,bad] at hn
    have z : v + v = x + y := by
      rw [eq,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
    rcases hn with a|b
    · rw [a] at z
      exact n (add_left_cancel z)
    · change v = y at b
      rw [b] at z
      exact n (add_right_cancel z).symm
  obtain ⟨f,g,_,inc⟩ := Q.twice a
  obtain ⟨i,hi⟩ := (inc f).mpr (Or.inl rfl)
  obtain ⟨j,hj⟩ := (inc g).mpr (Or.inr rfl)
  have two (k) := (Q.edge_incident_iff op nov k).trans (inc k)
  have vf := (two f).mpr (Or.inl rfl)
  have vg := (two g).mpr (Or.inr rfl)
  obtain ⟨U,o,u,near⟩ := Q.quads_near v
  have fg := (Q.face_edge_eq f i).symm.trans ((congrArg Q.edge (hi.trans hj.symm)).trans
    (Q.face_edge_eq g j))
  have left := ((Q.quad g).sides j).1
  have right := ((Q.quad f).sides i).1
  rw [← fg] at left
  rw [fg] at right
  obtain ⟨L,M,w,height⟩ := (Q.quad f).folded (Q.quad g) vf vg i j
    (left (left_mem_segment _ _ _)) (left (right_mem_segment _ _ _))
    (right (left_mem_segment _ _ _)) (right (right_mem_segment _ _ _))
  refine ⟨(Q.skin v).mpr ⟨f,vf⟩,U,o,u,L,M,w,fun z hz => height z ?_⟩
  obtain ⟨k,hk,hzk⟩ := near z hz
  rcases (two k).mp hk with rfl|rfl
  · exact Or.inl hzk
  · exact Or.inr hzk

noncomputable def normal (x y : X) : X →ₗ[ℝ] ℝ where
  toFun w := ∑ j, (y j - x j) * w j
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem plane_iff (x y z m : X) :
    (∑ j, (y j - x j) * (z j - m j)) = 0 ↔ normal x y z = normal x y m := by
  change normal x y (z-m) = 0 ↔ _
  rw [map_sub,sub_eq_zero]

private theorem shrink (m w : X) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t ≤ b →
      m + t • w ∈ Metric.ball m r ∧ m - t • w ∈ Metric.ball m r := by
  refine ⟨r / (‖w‖+1), by positivity,fun t pos le => ?_⟩
  have lt : ‖t • w‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    have ok := (le_div_iff₀ (show 0 < ‖w‖+1 by positivity)).mp le
    linarith only [ok,pos]
  rw [Metric.mem_ball,Metric.mem_ball,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,
    sub_right_comm,sub_self,zero_sub,norm_neg]
  exact ⟨lt,lt⟩

/-- A straight angle fails the strict test. Translation of the interior chord
    into an arbitrarily close exterior point contradicts slice convexity. -/
theorem angle_reflex {x y : X} (ne : x ≠ y) (wide : WiderThanPi K x y) : Reflex K {x,y} := by
  let m := (1/2:ℝ) • (x+y)
  let P := normal x y
  obtain ⟨out,w,_,orth,r,pr,inside⟩ := wide
  change P w = 0 at orth
  refine ⟨x,y,ne,rfl,r,pr,fun s ps _ cv => ?_⟩
  obtain ⟨b,pb,hb⟩ := shrink m w s ps
  let t := min b r
  have pt : 0 < t := lt_min pb pr
  have z := inside t pt (min_le_right _ _)
  have j := hb t pt (min_le_left _ _)
  let U := interior K ∩ Metric.ball m s
  have openU : IsOpen U := isOpen_interior.inter Metric.isOpen_ball
  obtain ⟨a,pa,ha⟩ := Metric.isOpen_iff.mp openU (m+t • w) ⟨z.1,j.1⟩
  obtain ⟨c,pc,hc⟩ := Metric.isOpen_iff.mp openU (m-t • w) ⟨z.2,j.2⟩
  obtain ⟨u,small,flat,miss⟩ := out (min a c) (lt_min pa pc)
  have pu : P u = P m := (plane_iff x y u m).mp flat
  have pos : u + t • w ∈ U := ha (by
    rw [Metric.mem_ball,dist_add_right]
    exact lt_of_lt_of_le (Metric.mem_ball.mp small) (min_le_left _ _))
  have neg : u - t • w ∈ U := hc (by
    rw [Metric.mem_ball,dist_sub_right]
    exact lt_of_lt_of_le (Metric.mem_ball.mp small) (min_le_right _ _))
  have hp : u+t • w ∈ crossSection K x y s :=
    ⟨interior_subset pos.1,pos.2,(plane_iff x y _ m).mpr (by
      change P (u+t • w) = P m
      rw [map_add,pu,map_smul P t w,orth,smul_zero,add_zero])⟩
  have hn : u-t • w ∈ crossSection K x y s :=
    ⟨interior_subset neg.1,neg.2,(plane_iff x y _ m).mpr (by
      change P (u-t • w) = P m
      rw [map_sub,pu,map_smul P t w,orth,smul_zero,sub_zero])⟩
  have hit := cv hp hn (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  rw [← smul_add,show u + t • w + (u - t • w) = u + u by abel,← two_smul ℝ u,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,
    one_smul] at hit
  exact miss hit.1


private theorem cut (x y : X) (s : ℝ) (m : X) (h : m = (1/2:ℝ) • (x+y)) :
    crossSection K x y s =
      K ∩ (Metric.ball m s ∩ {z | normal x y z = normal x y m}) := by
  ext z
  simp only [crossSection,h,mem_inter_iff,mem_setOf_eq,plane_iff]

theorem reflex_angle {x y : X} (d : Domain K) (s : Surface K B) (e : Edge B {x,y})
    (n : x ≠ y) {r : ℝ} (pr : 0 < r)
    (bad : ∀ a : ℝ, 0 < a → a ≤ r → ¬ Convex ℝ (crossSection K x y a)) :
    WiderThanPi K x y := by
  let m := (1/2:ℝ) • (x+y)
  let P := normal x y
  let T (a : ℝ) := Metric.ball m a ∩ {z | P z = P m}
  have cv (a : ℝ) : Convex ℝ (T a) :=
    (convex_ball _ _).inter (convex_hyperplane P.isLinear (P m))
  have no (a : ℝ) (pa : 0 < a) (le : a ≤ r) : ¬ Convex ℝ (K ∩ T a) := by
    have h := bad a pa le
    rw [cut x y a m rfl] at h
    exact h
  refine ⟨fun a pa => ?_,?_⟩
  · obtain ⟨z,hz,miss⟩ := Set.not_subset.mp (show ¬ T (min a r) ⊆ K by
      intro sub
      apply no _ (lt_min pa pr) (min_le_right _ _)
      rw [inter_eq_self_of_subset_right sub]
      exact cv _)
    exact ⟨z,Metric.ball_subset_ball (min_le_left _ _) hz.1,(plane_iff x y z m).mpr hz.2,miss⟩
  obtain ⟨fr,U,o,mu,L,M,both,fold⟩ := edge_fold s e n m rfl
  obtain ⟨b,pb,C⟩ := classify d o mu fr L M both fold
  let a := min b r
  have nc := no a (lt_min pb pr) (min_le_right _ _)
  have sub : T a ⊆ Metric.ball m b :=
    fun _ h => Metric.ball_subset_ball (min_le_left _ _) h.1
  rcases C with lc|⟨eq,inside⟩
  · exfalso
    apply nc
    have h := lc.inter (cv a)
    rw [inter_assoc,inter_eq_self_of_subset_right sub] at h
    exact h
  have escape (A : X →ₗ[ℝ] ℝ) (im : ∀ z ∈ T a, A z ≤ A m → z ∈ K) :
      ∃ z ∈ K ∩ T a, A m < A z := by
    by_contra! nohit
    apply nc
    have same : K ∩ T a = {z | A z ≤ A m} ∩ T a := by
      ext z
      exact ⟨fun h => ⟨nohit z h,h.2⟩,fun h => ⟨im z h.2 h.1,h.2⟩⟩
    rw [same]
    exact (convex_halfSpace_le A.isLinear _).inter (cv a)
  obtain ⟨u,hu,lu⟩ := escape L (fun z hz j => (eq z (sub hz)).mpr (Or.inl j))
  obtain ⟨v,hv,mv⟩ := escape M (fun z hz j => (eq z (sub hz)).mpr (Or.inr j))
  have um := ((eq u (sub hu.2)).mp hu.1).resolve_left (not_le.mpr lu)
  have vl := ((eq v (sub hv.2)).mp hv.1).resolve_right (not_le.mpr mv)
  let w := v-u
  have lw : L w < 0 := by rw [show w = v-u by rfl,map_sub]; exact sub_neg.mpr (vl.trans_lt lu)
  have mw : 0 < M w := by rw [show w = v-u by rfl,map_sub]; exact sub_pos.mpr (um.trans_lt mv)
  obtain ⟨c,pc,small⟩ := shrink m w b pb
  refine ⟨w,fun h => ?_,?_,c,pc,fun t pt lt => ?_⟩
  · rw [h,map_zero] at lw
    exact lt_irrefl _ lw
  · change P (v-u) = 0
    rw [map_sub,show P v = P m from hv.2.2,show P u = P m from hu.2.2,sub_self]
  · have sp := small t pt lt
    refine ⟨inside _ sp.1 (Or.inl ?_),inside _ sp.2 (Or.inr ?_)⟩
    · rw [map_add,map_smul L t w,smul_eq_mul]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg pt lw)
    · rw [map_sub,map_smul M t w,smul_eq_mul]
      exact sub_lt_self _ (mul_pos pt mw)

theorem reflex_iff_angle {e} (d : Domain K) (s : Surface K B) (orig : Edge B e) :
    Reflex K e ↔ ∃ x y, x ≠ y ∧ e = {x,y} ∧ WiderThanPi K x y := by
  constructor
  · rintro ⟨x,y,n,rfl,_,pr,h⟩
    exact ⟨x,y,n,rfl,reflex_angle d s orig n pr h⟩
  · rintro ⟨x,y,n,rfl,w⟩
    exact angle_reflex n w

theorem flat_seam {x y : X} (d : Domain K) (s : Surface K B) (orig : Edge B {x,y})
    (ne : x ≠ y) {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0)
    (flat : ∀ A ∈ B, (1/2:ℝ) • (x+y) ∈ body A → ∀ z ∈ body A,
      L z = L ((1/2:ℝ) • (x+y))) : ¬ Reflex K {x,y} := by
  let m := (1/2:ℝ) • (x+y)
  have fr := (edge_fold s orig ne m rfl).1
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨U,op,mu,near⟩ := Q.quads_near m
  have folded : OnFold (U ∩ frontier K) m L L := by
    intro z hz
    obtain ⟨f,t,h⟩ := near z hz
    have e : L z = L m := flat (Q.quad f).v ((l _).mpr ⟨f,rfl⟩) t z h
    exact Or.inl ⟨e,e.ge⟩
  obtain ⟨w,_,nw⟩ := FacetGeometry.off_plane isOpen_univ univ_nonempty nz m
  have both : ∃ v : X, L v < 0 ∧ L v < 0 := by
    rcases lt_or_gt_of_ne nw with h|h
    · exact ⟨_,h,h⟩
    · have e : L (-(w-m)) < 0 := by rw [map_neg]; exact neg_neg_of_pos h
      exact ⟨_,e,e⟩
  obtain ⟨r,p,cs⟩ := classify d op mu fr L L both folded
  have cv : Convex ℝ (K ∩ Metric.ball m r) := by
    rcases cs with h|⟨h,_⟩
    · exact h
    · have eq : K ∩ Metric.ball m r = {z | L z ≤ L m} ∩ Metric.ball m r := by
        ext z
        refine and_congr_left fun hz => ?_
        rw [h z hz,or_self]
        rfl
      rw [eq]
      exact (convex_halfSpace_le L.isLinear _).inter (convex_ball _ _)
  apply locally_convex_not_reflex
  intro a b _ ab
  refine ⟨r,p,?_⟩
  rcases Set.pair_eq_pair_iff.mp ab with h|h
  · rw [← h.1,← h.2]
    exact cv
  · rw [← h.1,← h.2,add_comm y x]
    exact cv

/-- A local 270-degree sector, without any global compactness claim. -/
theorem reentrant_section :
    Reflex {z | z 0 ≤ 0 ∨ z 1 ≤ 0} {![0,0,(-1:ℝ)],![0,0,(1:ℝ)]} := by
  let x : X := ![0,0,-1]
  let y : X := ![0,0,1]
  have ne : x ≠ y := by
    intro e
    have q := congrFun e 2
    norm_num [x,y] at q
  apply angle_reflex ne
  have mid : (1/2:ℝ) • (x+y) = 0 := by
    funext j
    fin_cases j <;> norm_num [x,y]
  unfold WiderThanPi
  rw [mid]
  refine ⟨fun r pr => ?_,![1,-1,0],?_,?_,1,zero_lt_one,fun t pt _ => ?_⟩
  · obtain ⟨a,pa,h⟩ := shrink 0 ![1,1,0] r pr
    refine ⟨_,(h a pa le_rfl).1,?_,?_⟩
    · norm_num [x,y,Fin.sum_univ_succ]
    · simp [pa.not_le]
  · intro h
    have e := congrFun h 0
    norm_num at e
  · norm_num [x,y,Fin.sum_univ_succ]
  · have u (i : Fin 3) : IsOpen {z : X | z i < 0} :=
      isOpen_lt (continuous_apply i) continuous_const
    constructor
    · apply interior_maximal (fun z (h : z ∈ {z : X | z 1 < 0}) => Or.inr (le_of_lt h)) (u 1)
      change (0 + t • (![1,-1,0] : X)) 1 < 0
      simp [pt]
    · apply interior_maximal (fun z (h : z ∈ {z : X | z 0 < 0}) => Or.inl (le_of_lt h)) (u 0)
      change (0 - t • (![1,-1,0] : X)) 0 < 0
      simp [pt]
end Aperture
end PolyHex.Prescribed.Unnumbered
