import CornerSeparation
namespace PolyHex.Prescribed.Unnumbered.SJ.Sign
open Cubical Set CubeExample HexSupport
noncomputable section
variable {p : Corner → X} {w : Corner → ℝ}

def basis (x : ℝ) (b : Bool) := if b then x else 1-x
def delta (a : ℝ) (b : Bool) := if b then a else -a

def weight (x d : X) (u : Corner) : ℝ :=
  delta (d 0) u.1 * basis (x 1) u.2.1 * basis (x 2) u.2.2 +
  basis (x 0) u.1 * delta (d 1) u.2.1 * basis (x 2) u.2.2 +
  basis (x 0) u.1 * basis (x 1) u.2.1 * delta (d 2) u.2.2

theorem scaled_bal (s : ℝ) (h : Bal p w) : Bal p (fun u => s*w u) := by
  constructor
  · rw [← Finset.mul_sum,h.1,mul_zero]
  · simp only [mul_smul,← Finset.smul_sum,h.2,smul_zero]

def single (x y z a b c : ℝ) := a*(1-y)*(1-z) - x*b*(1-z) - x*(1-y)*c
def double (x y z a b c : ℝ) := a*y*(1-z) + x*b*(1-z) - x*y*c

theorem propagate {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ≤ 1) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (start : 0 < single x y z a b c) : 0 ≤ double x y z a b c := by
  have low := sub_nonneg.mpr hz
  have small : 0 < 1-y := by
    by_contra! h
    have e := le_antisymm h (sub_nonneg.mpr hy.2)
    simp only [single,e,mul_zero,zero_mul,sub_zero] at start
    exact not_le_of_gt (sub_pos.mp start) (mul_nonneg (mul_nonneg hx hb) low)
  apply nonneg_of_mul_nonneg_right _ small
  have id : double x y z a b c * (1-y) =
      single x y z a b c * y + x*b*(1-z) := by unfold single double; ring
  rw [mul_comm,id]
  exact add_nonneg (mul_nonneg start.le hy.1) (mul_nonneg (mul_nonneg hx hb) low)

theorem force_one (P : Planes p) (h : Bal p w) (f : Fin 6) (u v t l : Corner)
    (faceSet : ¬ On f u ∧ ∀ j, ¬ On f j → j = u ∨ j = v ∨ j = t ∨ j = l)
    {x y z a b c : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (eq : w u = single x y z a b c)
    (fv : w v = double x y z a b c)
    (ft : w t = double x z y a c b)
    (fl : w l = a*y*z + x*b*z + x*y*c) : w u ≤ 0 := by
  by_contra! gt
  have s := gt
  rw [eq] at s
  have r : 0 < single x z y a c b := by
    rw [show single x z y a c b = single x y z a b c by unfold single; ring]
    exact s
  have nn : ∀ j, ¬ On f j → 0 ≤ w j := by
    intro j n
    rcases faceSet.2 j n with rfl|rfl|rfl|rfl
    · exact gt.le
    · rw [fv]
      exact propagate hx.1 hy hz.2 hb hc s
    · rw [ft]
      exact propagate hx.1 hz hy.2 hc hb r
    · rw [fl]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ha hy.1) hz.1)
        (mul_nonneg (mul_nonneg hx.1 hb) hz.1)) (mul_nonneg (mul_nonneg hx.1 hy.1) hc)
  exact gt.ne' (restrict_face P h f nn u faceSet.1)

set_option maxHeartbeats 1900000 in
theorem directed (P : Planes p) {x d : X} (hx : x ∈ cube) (hd : ∀ i, 0 ≤ d i)
    (bal : Bal p (weight x d)) : ∀ u, weight x d u = 0 := by
  have box (i) : x i ∈ Icc (0:ℝ) 1 := ⟨hx.1 i,hx.2 i⟩
  have rev (i) : 1-x i ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (box i).2,sub_le_self _ (box i).1⟩
  have bot : weight x d base ≤ 0 := by
    simp only [weight,base,basis,delta,Bool.false_eq_true,if_false]
    exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd 0))
        (rev 1).1) (rev 2).1)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (rev 0).1
        (neg_nonpos.mpr (hd 1))) (rev 2).1))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (rev 0).1 (rev 1).1) (neg_nonpos.mpr (hd 2)))
  have cap : 0 ≤ weight x d (true,true,true) := by
    simp only [weight,basis,delta,if_true]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hd 0) (box 1).1) (box 2).1)
      (mul_nonneg (mul_nonneg (box 0).1 (hd 1)) (box 2).1))
      (mul_nonneg (mul_nonneg (box 0).1 (box 1).1) (hd 2))
  have neg0 : weight x d (true,false,false) ≤ 0 := by
    apply force_one P bal (low 0) (true,false,false) (true,true,false) (true,false,true) (true,true,true)
      (by decide) (box 0) (box 1) (box 2) (hd 0) (hd 1) (hd 2) <;>
        simp [weight,basis,delta,single,double] <;> ring
  have neg1 : weight x d (false,true,false) ≤ 0 := by
    apply force_one P bal (low 1) (false,true,false) (false,true,true) (true,true,false) (true,true,true)
      (by decide) (box 1) (box 2) (box 0) (hd 1) (hd 2) (hd 0) <;>
        simp [weight,basis,delta,single,double] <;> ring
  have neg2 : weight x d (false,false,true) ≤ 0 := by
    apply force_one P bal (low 2) (false,false,true) (true,false,true) (false,true,true) (true,true,true)
      (by decide) (box 2) (box 0) (box 1) (hd 2) (hd 0) (hd 1) <;>
        simp [weight,basis,delta,single,double] <;> ring
  have pos0 : 0 ≤ weight x d (false,true,true) := by
    have e : (-1) * weight x d (false,true,true) ≤ 0 := by
      apply force_one P (scaled_bal (-1) bal) (highFace 0) (false,true,true) (false,false,true) (false,true,false) (false,false,false)
        (by decide) (rev 0) (rev 1) (rev 2) (hd 0) (hd 1) (hd 2) <;>
          simp [weight,basis,delta,single,double] <;> ring
    simpa using e
  have pos1 : 0 ≤ weight x d (true,false,true) := by
    have e : (-1) * weight x d (true,false,true) ≤ 0 := by
      apply force_one P (scaled_bal (-1) bal) (highFace 1) (true,false,true) (true,false,false) (false,false,true) (false,false,false)
        (by decide) (rev 1) (rev 2) (rev 0) (hd 1) (hd 2) (hd 0) <;>
          simp [weight,basis,delta,single,double] <;> ring
    simpa using e
  have pos2 : 0 ≤ weight x d (true,true,false) := by
    have e : (-1) * weight x d (true,true,false) ≤ 0 := by
      apply force_one P (scaled_bal (-1) bal) (highFace 2) (true,true,false) (false,true,false) (true,false,false) (false,false,false)
        (by decide) (rev 2) (rev 0) (rev 1) (hd 2) (hd 0) (hd 1) <;>
          simp [weight,basis,delta,single,double] <;> ring
    simpa using e
  refine rigid P bal bot ?_ ?_
  · intro i
    fin_cases i
    · exact neg0
    · exact neg1
    · exact neg2
  · intro u m e
    rcases (by decide : ∀ u, u ≠ base → (∀ i, u ≠ nextBit i) →
      u = (false,true,true) ∨ u = (true,false,true) ∨ u = (true,true,false) ∨
      u = (true,true,true)) u m e with rfl|rfl|rfl|rfl
    · exact pos0
    · exact pos1
    · exact pos2
    · exact cap

def switch (s u : Corner) : Corner := (s.1 ^^ u.1,s.2.1 ^^ u.2.1,s.2.2 ^^ u.2.2)
def shuffle (s : Corner) : Corner ≃ Corner where
  toFun := switch s
  invFun := switch s
  left_inv := (by decide : ∀ s u, switch s (switch s u) = u) s
  right_inv := (by decide : ∀ s u, switch s (switch s u) = u) s

def mirror (s : Corner) (f : Fin 6) : Fin 6 := wall (switch s (cycle f 0)) (axis f)

def reflect_planes (P : Planes p) (s : Corner) : Planes (p ∘ shuffle s) where
  cut f := P.cut (mirror s f)
  rhs f := P.rhs (mirror s f)
  eq f u a := P.eq _ _ ((by decide : ∀ s f u, On f u → On (mirror s f) (switch s u)) s f u a)
  pos f u a := P.pos _ _ ((by decide : ∀ s f u, ¬ On f u → ¬ On (mirror s f) (switch s u)) s f u a)

def turn (s : Corner) (x : X) : X := fun i => if coords s i then 1-x i else x i
def turnD (s : Corner) (d : X) : X := fun i => if coords s i then -d i else d i

theorem reflected (s u : Corner) (x d : X) :
    weight (turn s x) (turnD s d) u = weight x d (shuffle s u) := by
  have changeN (v : ℝ) (a b : Bool) :
      basis (if a then 1-v else v) b = basis v (a ^^ b) := by
    cases a <;> cases b <;> simp [basis]
  have changeD (v : ℝ) (a b : Bool) :
      delta (if a then -v else v) b = delta v (a ^^ b) := by
    cases a <;> cases b <;> simp [delta]
  simp only [weight,turn,turnD,changeN,changeD]
  rfl

theorem marginal (x d : X) (i : Fin 3) :
    ∑ u, weight x d u * corner u i = d i := by
  fin_cases i <;>
    simp [Corner,Fintype.sum_prod_type,Fintype.sum_bool,weight,basis,delta,corner,coords,val] <;> ring

theorem weight_sum (x d : X) : ∑ u, weight x d u = 0 := by
  simp [Corner,Fintype.sum_prod_type,Fintype.sum_bool,weight,basis,delta]
  ring

theorem zero_direction (P : Planes p) {x d : X} (hx : x ∈ cube) (bal : Bal p (weight x d)) : d = 0 := by
  let s := (decide (d 0 < 0),decide (d 1 < 0),decide (d 2 < 0))
  have inside : turn s x ∈ cube := by
    have bd (i) : turn s x i ∈ Icc (0:ℝ) 1 := by
      have a : 0 ≤ x i := hx.1 i
      have b : x i ≤ 1 := hx.2 i
      unfold turn
      split
      · exact ⟨sub_nonneg.mpr b,sub_le_self _ a⟩
      · exact ⟨a,b⟩
    exact ⟨fun i => (bd i).1,fun i => (bd i).2⟩
  have pos (i) : 0 ≤ turnD s d i := by
    have q : coords s i = decide (d i < 0) := by fin_cases i <;> rfl
    unfold turnD
    rw [q]
    simp only [decide_eq_true_eq]
    split <;> linarith
  have bal' : Bal (p ∘ shuffle s) (weight (turn s x) (turnD s d)) := by
    refine ⟨weight_sum _ _,?_⟩
    simp only [reflected,Function.comp_apply]
    rw [Equiv.sum_comp (shuffle s) (fun u => weight x d u • p u)]
    exact bal.2
  have z := directed (reflect_planes P s) inside pos bal'
  have g (u) : weight x d u = 0 := by
    obtain ⟨j,rfl⟩ := (shuffle s).surjective u
    rw [← reflected,z]
  funext i
  rw [← marginal x d i]
  simp only [g,zero_mul,Finset.sum_const_zero,Pi.zero_apply]

def derivative (p : Corner → X) (x : X) : X →ₗ[ℝ] X where
  toFun d := ∑ i, d i • column p x i
  map_add' := by
    intro a b
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

set_option maxHeartbeats 1600000 in
theorem weight_image (p : Corner → X) (x d : X) :
    ∑ u, weight x d u • p u = derivative p x d := by
  funext j
  change _ = (∑ i, d i • column p x i) j
  simp [Corner,Fintype.sum_prod_type,Fintype.sum_bool,weight,basis,delta,Finset.sum_apply,
    column,trilinear,blend,Function.update,Fin.sum_univ_succ,
    show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide]
  ring

theorem nonsingular (P : Planes p) {x} (hx : x ∈ cube) : jac p x ≠ 0 := by
  have inj : Function.Injective (derivative p x) := by
    intro a b eq
    apply sub_eq_zero.mp
    exact zero_direction P hx ⟨weight_sum _ _,by rw [weight_image,map_sub,eq,sub_self]⟩
  have onto := LinearMap.injective_iff_surjective.mp inj
  choose v eq using fun j : Fin 3 => onto (fun i => if i = j then 1 else 0)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => column p x j i
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => v j i
  have unit : A * V = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← show derivative p x (v j) i = _ from congrFun (eq j) i]
    change (∑ k, column p x k i * v j k) = (∑ k, v j k • column p x k) i
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have determinant : A.det = jac p x := by
    rw [Matrix.det_fin_three]
    simp only [A,Matrix.of_apply,jac,det]
    ring
  have m := congrArg Matrix.det unit
  rw [Matrix.det_mul,Matrix.det_one,determinant] at m
  intro e
  rw [e,zero_mul] at m
  exact zero_ne_one m

theorem cont_column (p : Corner → X) (i : Fin 3) : Continuous (fun x => column p x i) := by
  apply continuous_pi
  intro j
  simp only [column,Pi.sub_apply,trilinear,blend,Function.update]
  split_ifs <;> fun_prop

theorem cont_det {Z : Type} [TopologicalSpace Z] {f g h : Z → X}
    (a : Continuous f) (b : Continuous g) (c : Continuous h) :
    Continuous (fun z => det (f z) (g z) (h z)) := by
  have u (i) := (continuous_apply i).comp a
  have v (i) := (continuous_apply i).comp b
  have t (i) := (continuous_apply i).comp c
  simp only [Function.comp_def] at u v t
  unfold det
  fun_prop

theorem len_positive {v : X} (n : v ≠ 0) : 0 < len v := by
  apply Real.sqrt_pos.mpr
  by_contra! h
  have a := sq_nonneg (v 0)
  have b := sq_nonneg (v 1)
  have c := sq_nonneg (v 2)
  apply n
  funext i
  fin_cases i
  · exact (sq_eq_zero_iff.mp (show v 0 ^ 2 = 0 by linarith))
  · exact (sq_eq_zero_iff.mp (show v 1 ^ 2 = 0 by linarith))
  · exact (sq_eq_zero_iff.mp (show v 2 ^ 2 = 0 by linarith))

theorem positive (P : Planes p) (o : Oriented p) {x : X} (hx : x ∈ cube) :
    0 < jac p x ∧ ∀ i, 0 < len (column p x i) := by
  have nz := nonsingular P hx
  constructor
  · by_contra! h
    have c : Continuous (jac p) :=
      cont_det (cont_column p 0) (cont_column p 1) (cont_column p 2)
    obtain ⟨y,hy,e⟩ := cube_convex.isPreconnected.intermediate_value hx
      (show (0:X) ∈ cube from left_mem_Icc.mpr zero_le_one)
      c.continuousOn (show 0 ∈ Icc (jac p x) (jac p 0) from ⟨h,o.le⟩)
    exact nonsingular P hy e
  · intro i
    apply len_positive
    intro e
    apply nz
    fin_cases i
    · change column p x 0 = 0 at e
      simp [jac,e,det]
    · change column p x 1 = 0 at e
      simp [jac,e,det]
    · change column p x 2 = 0 at e
      simp [jac,e,det]

def swap (u : Corner) : Corner := (u.2.1,u.1,u.2.2)
def swapSide (f : Fin 6) : Fin 6 := ![2,3,0,1,4,5] f

def swap_planes (P : Planes p) : Planes (p ∘ swap) where
  cut f := P.cut (swapSide f)
  rhs f := P.rhs (swapSide f)
  eq f u a := P.eq _ _ ((by decide : ∀ f u, On f u → On (swapSide f) (swap u)) f u a)
  pos f u a := P.pos _ _ ((by decide : ∀ f u, ¬ On f u → ¬ On (swapSide f) (swap u)) f u a)

theorem origin (p : Corner → X) :
    jac p 0 = det (p (nextBit 0)-p base) (p (nextBit 1)-p base) (p (nextBit 2)-p base) := by
  have e (i) : column p 0 i = p (nextBit i)-p base := by
    rw [column,show Function.update (0:X) i 1 = corner (nextBit i) by
      funext j; fin_cases i <;> fin_cases j <;> rfl,
      show Function.update (0:X) i 0 = corner base by
      funext j; fin_cases i <;> fin_cases j <;> rfl,interpolate,interpolate]
  rw [jac,e,e,e]

theorem oriented (c : HexCell) : ∃ a : HexCell, a.body = c.body ∧ Oriented a.corner := by
  obtain ⟨P⟩ := c.exists_planes
  rcases lt_or_gt_of_ne (nonsingular P (show (0:X) ∈ cube from left_mem_Icc.mpr zero_le_one)) with neg|pos
  · refine ⟨(swap_planes P).cell,?_,?_⟩
    · rw [c.hull]
      change convexHull ℝ (range (c.corner ∘ swap)) = convexHull ℝ (range c.corner)
      rw [range_comp,show range swap = univ from range_eq_univ.mpr
        (fun u => ⟨swap u,rfl⟩),image_univ]
    · change 0 < jac (c.corner ∘ swap) 0
      rw [origin]
      rw [origin] at neg
      change 0 < det (c.corner (nextBit 1)-c.corner base)
        (c.corner (nextBit 0)-c.corner base) (c.corner (nextBit 2)-c.corner base)
      unfold det at neg ⊢
      linarith
  · exact ⟨c,rfl,pos⟩

theorem cont_len {f : X → X} (c : Continuous f) : Continuous (fun x => len (f x)) := by
  have h (i) := (continuous_apply i).comp c
  simp only [Function.comp_def] at h
  unfold len
  fun_prop

theorem quality (c : HexCell) (o : Oriented c.corner) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ cube, r ≤ scaled c.corner x := by
  obtain ⟨P⟩ := c.exists_planes
  have den (x) (hx : x ∈ cube) : 0 < denom c.corner x :=
    let h := (positive P o hx).2
    mul_pos (mul_pos (h 0) (h 1)) (h 2)
  have cont : ContinuousOn (scaled c.corner) cube :=
    (cont_det (cont_column c.corner 0) (cont_column c.corner 1)
      (cont_column c.corner 2)).continuousOn.div
        (((cont_len (cont_column c.corner 0)).mul
          (cont_len (cont_column c.corner 1))).mul
            (cont_len (cont_column c.corner 2))).continuousOn (fun x hx => (den x hx).ne')
  obtain ⟨x,hx,h⟩ := CubeExample.domain.compact.exists_isMinOn CubeExample.domain.connected.nonempty cont
  exact ⟨_,div_pos (positive P o hx).1 (den x hx),fun _ hy => h hy⟩

theorem cell_bound (c : HexCell) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : HexCell, a.body = c.body ∧ Oriented a.corner ∧
      ∀ x ∈ cube, r ≤ scaled a.corner x := by
  obtain ⟨a,eq,o⟩ := oriented c
  obtain ⟨r,hr,b⟩ := quality a o
  exact ⟨r,hr,a,eq,o,b⟩
end
end PolyHex.Prescribed.Unnumbered.SJ.Sign

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads

theorem planar_hex_positive (c : HexCell) (o : SJ.Oriented c.corner)
    (x : X) (h : x ∈ CubeExample.cube) :
    0 < SJ.jac c.corner x ∧ ∀ j, 0 < SJ.len (SJ.column c.corner x j) := by
  obtain ⟨P⟩ := c.exists_planes
  exact SJ.Sign.positive P o h

theorem mesh_positive {K B C} (m : Mesh K B C) : ∃ r : ℝ, 0 < r ∧ SJ.Good C r := by
  classical
  suffices ∀ A : Finset (Set X), A ⊆ C → ∃ r : ℝ, 0 < r ∧ SJ.Good A r from
    this C (Finset.Subset.refl _)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨1,zero_lt_one,fun x h => (Finset.not_mem_empty x h).elim⟩
  | @insert x A _ ih =>
    intro sub
    have a := sub (Finset.mem_insert_self _ _)
    obtain ⟨r,hr,ar⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
    obtain ⟨c,eq⟩ := (hexCell_iff_unitCube x).mpr ⟨m.compact _ a,m.convex _ a,m.cube _ a⟩
    obtain ⟨t,ht,b,hb,o,s⟩ := SJ.Sign.cell_bound c
    refine ⟨min r t,lt_min hr ht,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact ⟨b,hb.trans eq,o,fun i hi => (min_le_right _ _).trans (s i hi)⟩
    · obtain ⟨u,e,p,q⟩ := ar y h
      exact ⟨u,e,p,fun i hi => (min_le_left _ _).trans (q i hi)⟩

theorem regular_instance_bound {η K B} (a : SJ.Regular η K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card ∧ ∃ r : ℝ, 0 < r ∧ SJ.Good C r := by
  obtain ⟨C,m,b⟩ := SJ.regular_size a
  exact ⟨C,m,b,mesh_positive m⟩
end PolyHex.Prescribed.Unnumbered
