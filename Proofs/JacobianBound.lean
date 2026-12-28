import JacobianBoxes
import PlanarJacobian
namespace PolyHex.Prescribed.Unnumbered.SJ.Bounds
open Set Cubical CubeExample HexSupport
open Function (update)
noncomputable section
variable {p : Corner → X} {a b x : X}

abbrev Index (n : ℕ) := Fin 3 → Fin (n+1)
def left {n} (k : Index n) : X := fun i => ((k i).val:ℝ) / (n+1:ℝ)
def right {n} (k : Index n) : X := fun i => ((k i).val+1:ℝ) / (n+1:ℝ)
def sample {n} (k : Index n) := node (left k) (right k)

theorem covered (n : ℕ) (h : x ∈ cube) : ∃ k : Index n, x ∈ Icc (left k) (right k) := by
  have pos : 0 < (n+1:ℝ) := by positivity
  have step (i : Fin 3) : ∃ j : Fin (n+1),
      (j.val:ℝ) / (n+1:ℝ) ≤ x i ∧ x i ≤ (j.val+1:ℝ) / (n+1:ℝ) := by
    have a : 0 ≤ x i := h.1 i
    have b : x i ≤ 1 := h.2 i
    let y := x i * (n+1:ℝ)
    have z : 0 ≤ y := mul_nonneg a pos.le
    have t : y ≤ (n+1:ℝ) := (mul_le_mul_of_nonneg_right b pos.le).trans_eq (one_mul _)
    by_cases s : y ≤ n
    · have e : ⌊y⌋₊ ≤ n := by
        exact_mod_cast (Nat.floor_le z).trans s
      refine ⟨⟨⌊y⌋₊,Nat.lt_succ_of_le e⟩, (div_le_iff₀ pos).mpr (Nat.floor_le z),?_⟩
      exact (le_div_iff₀ pos).mpr (Nat.lt_floor_add_one y).le
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,(div_le_iff₀ pos).mpr (le_of_not_ge s),
        (le_div_iff₀ pos).mpr t⟩
  choose k h₁ h₂ using step
  exact ⟨k,h₁,h₂⟩

theorem sample_mem {n : ℕ} (k : Index n) (u : Corner) :
    sample k u ∈ cube ∧ dist (sample k u) (left k) ≤ 1/(n+1:ℝ) := by
  have pos : 0 < (n+1:ℝ) := by positivity
  have gap (i) : right k i = left k i + 1/(n+1:ℝ) := add_div _ _ _
  have a (i) : 0 ≤ left k i := by unfold left; positivity
  have le (i) : left k i ≤ right k i := (gap i).symm ▸ le_add_of_nonneg_right (by positivity)
  have b (i) : right k i ≤ 1 := by
    rw [right,div_le_iff₀ pos,one_mul]
    exact_mod_cast (k i).isLt
  have e (i) : left k i ≤ sample k u i ∧ sample k u i ≤ right k i := by
    unfold sample node
    split
    · exact ⟨le i,le_rfl⟩
    · exact ⟨le_rfl,le i⟩
  refine ⟨⟨fun i => (a i).trans (e i).1,fun i => (e i).2.trans (b i)⟩,?_⟩
  apply (dist_pi_le_iff (by positivity : 0 ≤ 1/(n+1:ℝ))).mpr
  intro i
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (e i).1)]
  linarith only [(e i).2,gap i]

/-- A finite determinant test. Each grid box uses three independently chosen corner arguments. -/
def Pass (p : Corner → X) (n : ℕ) (m : ℝ) : Prop :=
  ∀ k : Index n, ∀ u v w, m ≤ mixed p (sample k u) (sample k v) (sample k w)

theorem lower {n m} (q : Pass p n m) (hx : x ∈ cube) : m ≤ jac p x := by
  obtain ⟨k,hk⟩ := covered n hx
  exact box_lower hk (q k)

theorem scaled_bound {n : ℕ} {m M : ℝ} (q : Pass p n m) (pm : 0 < m)
    (e : EdgeBound p M) (pos : 0 < M) (hx : x ∈ cube) :
    m / (2*M)^3 ≤ scaled p x := by
  have hj := pm.trans_le (lower q hx)
  have nn (i) : 0 < len (column p x i) := by
    apply Sign.len_positive
    intro bad
    fin_cases i
    · change column p x 0 = 0 at bad
      simp [jac,bad,det] at hj
    · change column p x 1 = 0 at bad
      simp [jac,bad,det] at hj
    · change column p x 2 = 0 at bad
      simp [jac,bad,det] at hj
  have d : denom p x ≤ (2*M)^3 := by
    rw [denom,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (length_bound pos e hx 0) (length_bound pos e hx 1)
      (nn 1).le (by positivity)) (length_bound pos e hx 2) (nn 2).le (by positivity)
  exact div_le_div₀ hj.le (lower q hx) (mul_pos (mul_pos (nn 0) (nn 1)) (nn 2)) d

theorem complete (c : HexCell) (o : Oriented c.corner) :
    ∃ n : ℕ, ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ Pass c.corner n m ∧ EdgeBound c.corner M := by
  let p := c.corner
  let T := cube ×ˢ cube ×ˢ cube
  let f : X × X × X → ℝ := fun v => mixed p v.1 v.2.1 v.2.2
  have cont : Continuous f :=
    Sign.cont_det ((Sign.cont_column p 0).comp continuous_fst)
      ((Sign.cont_column p 1).comp (continuous_fst.comp continuous_snd))
      ((Sign.cont_column p 2).comp (continuous_snd.comp continuous_snd))
  have cc : Continuous (jac p) :=
    Sign.cont_det (Sign.cont_column p 0) (Sign.cont_column p 1) (Sign.cont_column p 2)
  have cmp := CubeExample.domain.compact
  obtain ⟨y,hy,minimal⟩ := cmp.exists_isMinOn CubeExample.domain.connected.nonempty cc.continuousOn
  let m := jac p y / 2
  have pm : 0 < m := half_pos (planar_hex_positive c o y hy).1
  have compact : IsCompact T := cmp.prod (cmp.prod cmp)
  obtain ⟨ε,hε,close⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) m pm
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let edge := fun t : Corner × Fin 3 × Fin 3 => |(p (flip t.1 t.2.1)-p t.1) t.2.2|
  obtain ⟨R,bd⟩ := (finite_range edge).bddAbove
  refine ⟨n,m,max 1 R,pm,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_,?_⟩
  · intro k u v w
    have hu := sample_mem k u
    have hv := sample_mem k v
    have hw := sample_mem k w
    have inside : left k ∈ cube := by
      have e : left k = sample k (false,false,false) := by
        funext j
        fin_cases j <;> rfl
      rw [e]
      exact (sample_mem k (false,false,false)).1
    have dist' : dist (sample k u,sample k v,sample k w) (left k,left k,left k) < ε := by
      rw [Prod.dist_eq,Prod.dist_eq]
      exact max_lt (hu.2.trans_lt hn) (max_lt (hv.2.trans_lt hn) (hw.2.trans_lt hn))
    have hd := close _ ⟨hu.1,hv.1,hw.1⟩ _ ⟨inside,inside,inside⟩ dist'
    rw [Real.dist_eq,abs_lt] at hd
    have eq : f (left k,left k,left k) = jac p (left k) := rfl
    change m ≤ f (sample k u,sample k v,sample k w)
    have le : 2*m ≤ jac p (left k) := (show 2*m = jac p y from by unfold m; ring).le.trans (minimal inside)
    linarith only [hd.1,le,eq]
  · intro u i j
    exact (show edge (u,i,j) ≤ R from bd (mem_range_self (u,i,j))).trans (le_max_right _ _)

end

namespace Rational
abbrev Vec := Fin 3 → ℚ
def blend (s a b : ℚ) := (1-s)*a + s*b

def trilinear (p : Corner → Vec) (x : Vec) : Vec := fun j =>
  blend (x 2)
    (blend (x 1)
      (blend (x 0) (p (false,false,false) j) (p (true,false,false) j))
      (blend (x 0) (p (false,true,false) j) (p (true,true,false) j)))
    (blend (x 1)
      (blend (x 0) (p (false,false,true) j) (p (true,false,true) j))
      (blend (x 0) (p (false,true,true) j) (p (true,true,true) j)))

def column (p : Corner → Vec) (x : Vec) (j : Fin 3) : Vec :=
  trilinear p (Function.update x j 1) - trilinear p (Function.update x j 0)

def det (a b c : Vec) : ℚ := a 0 * (b 1*c 2 - b 2*c 1) -
  b 0 * (a 1*c 2 - a 2*c 1) + c 0 * (a 1*b 2 - a 2*b 1)

def point {n} (k : Index n) (u : Corner) : Vec := fun i =>
  if ![u.1,u.2.1,u.2.2] i then ((k i).val+1:ℚ) / (n+1:ℚ) else ((k i).val:ℚ) / (n+1:ℚ)

def test (p : Corner → Vec) (n : ℕ) (m M : ℚ) : Bool :=
  decide (0 < m ∧ 0 < M ∧
    (∀ k : Index n, ∀ u v w : Corner,
      m ≤ det (column p (point k u) 0) (column p (point k v) 1) (column p (point k w) 2)) ∧
    ∀ u i j, |p (flip u i) j - p u j| ≤ M)

noncomputable section
def real (x : Vec) : X := fun i => x i
def embed (p : Corner → Vec) : Corner → X := real ∘ p

theorem point_real {n} (k : Index n) (u) : real (point k u) = sample k u := by
  funext i
  simp only [real,point,sample,node,left,right,CubeExample.coords]
  split <;> push_cast <;> rfl

theorem update_real (x : Vec) (i : Fin 3) (q : ℚ) :
    real (update x i q) = update (real x) i (q:ℝ) := by
  funext j
  by_cases eq : j = i <;> simp [update,real,eq]

theorem tri_real (p : Corner → Vec) (x : Vec) :
    real (trilinear p x) = SJ.trilinear (embed p) (real x) := by
  funext i
  simp [real,embed,trilinear,blend,SJ.trilinear,SJ.blend]

theorem col_real (p : Corner → Vec) (x : Vec) (i) :
    real (column p x i) = SJ.column (embed p) (real x) i := by
  have sub (v w : Vec) : real (v-w) = real v - real w := by
    funext j
    simp [real]
  simp only [column,sub,tri_real,update_real,Rat.cast_one,Rat.cast_zero,SJ.column]

theorem det_real (a b c : Vec) :
    (det a b c : ℝ) = SJ.det (real a) (real b) (real c) := by
  simp [real,det,SJ.det]

variable {p : Corner → Vec} {n : ℕ} {m M : ℚ}
theorem test_iff : test p n m M = true ↔
    0 < (m:ℝ) ∧ 0 < (M:ℝ) ∧ Pass (embed p) n m ∧ EdgeBound (embed p) M := by
  have col (k : Index n) (u) (i) :
      SJ.column (embed p) (sample k u) i = real (column p (point k u) i) := by
    rw [col_real,point_real]
  have bd (u i j) : (embed p (flip u i)-embed p u) j =
      ((p (flip u i) j - p u j:ℚ):ℝ) := by simp [embed,real]
  simp only [test,decide_eq_true_eq,Pass,mixed,col,← det_real,EdgeBound,bd,← Rat.cast_abs,
    Rat.cast_le,Rat.cast_pos]

theorem sound (ok : test p n m M = true) :
    0 < (m:ℝ)/(2*(M:ℝ))^3 ∧ ∀ x ∈ cube, (m:ℝ)/(2*(M:ℝ))^3 ≤ scaled (embed p) x := by
  obtain ⟨a,b,q,e⟩ := test_iff.mp ok
  exact ⟨by positivity, fun _ h => scaled_bound q a e b h⟩

theorem exists_test (c : HexCell) (hp : c.corner = embed p) (o : Oriented c.corner) :
    ∃ n m M, test p n m M = true := by
  obtain ⟨n,a,b,ha,hb,h,e⟩ := complete c o
  obtain ⟨m,pm,sm⟩ := exists_rat_btwn ha
  obtain ⟨M,big⟩ := exists_rat_gt b
  refine ⟨n,m,M,test_iff.mpr ⟨pm,hb.trans big,?_,?_⟩⟩
  · rw [← hp]
    exact fun k u v w => sm.le.trans (h k u v w)
  · rw [← hp]
    exact fun u i j => (e u i j).trans big.le
end
end Rational
end PolyHex.Prescribed.Unnumbered.SJ.Bounds
