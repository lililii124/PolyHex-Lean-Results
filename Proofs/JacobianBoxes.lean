import RegularQuality
namespace PolyHex.Prescribed.Unnumbered.SJ.Bounds
open Set Cubical CubeExample HexSupport
open Function (update)
noncomputable section
variable {p : Corner → X} {a b x : X}

def node (a b : X) (u : Corner) : X := fun i => if coords u i then b i else a i

def Separate (f : X → X) : Prop :=
  ∀ (x : X) (i : Fin 3) (r s t v : ℝ), r+s = 1 →
    f (update x i (r*t+s*v)) = r • f (update x i t) + s • f (update x i v)

theorem map_separate (p : Corner → X) : Separate (trilinear p) := by
  intro x i r s t v sum
  rw [affine_line p x i (r*t+s*v),affine_line p x i t,affine_line p x i v]
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,sum,one_smul,smul_smul,smul_smul,← add_smul]

theorem col_separate (p : Corner → X) (j) : Separate (fun x => column p x j) := by
  intro x i r s t v sum
  by_cases eq : i = j
  · subst j
    simp only [column,Function.update_idem,← add_smul,sum,one_smul]
  · simp only [column,Function.update_comm eq,map_separate p _ i r s t v sum,smul_sub]
    abel

theorem transfer {f : X → X} (lin : Separate f) (hx : x ∈ Icc a b)
    {S : Set X} (cv : Convex ℝ S) (hit : ∀ u, f (node a b u) ∈ S) : f x ∈ S := by
  let z (k : ℕ) (s : Fin 3 → Bool) : X :=
    fun j => if j.val < k then x j else if s j then b j else a j
  have aux (k : ℕ) (le : k ≤ 3) : ∀ s, f (z k s) ∈ S := by
    induction k with
    | zero =>
      intro s
      have eq : z 0 s = node a b (s 0,s 1,s 2) := by
        funext j
        fin_cases j <;> rfl
      rw [eq]
      exact hit _
    | succ k ih =>
      intro s
      let i : Fin 3 := ⟨k,le⟩
      have prev (e : Bool) :
          update (z (k+1) s) i (if e then b i else a i) = z k (update s i e) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [z,i]
        · have ne : j.val ≠ k := fun eq => h (Fin.ext eq)
          rw [Function.update_noteq h]
          simp only [z,Function.update_noteq h]
          split_ifs <;> first | rfl | omega
      have t : x i ∈ segment ℝ (a i) (b i) := by
        rw [segment_eq_Icc ((hx.1 i).trans (hx.2 i))]
        exact ⟨hx.1 i,hx.2 i⟩
      obtain ⟨r,v,hr,hv,rv,e⟩ := t
      have mid : update (z (k+1) s) i (r*a i+v*b i) = z (k+1) s := by
        have eq : r*a i+v*b i = z (k+1) s i := e.trans (if_pos (Nat.lt_succ_self k)).symm
        rw [eq,Function.update_eq_self]
      rw [← mid,lin _ _ _ _ _ _ rv]
      apply cv _ _ hr hv rv
      · rw [show update (z (k+1) s) i (a i) = _ from prev false]
        exact ih (by omega) _
      · rw [show update (z (k+1) s) i (b i) = _ from prev true]
        exact ih (by omega) _
  have eq : z 3 (fun _ => false) = x := funext fun i => if_pos i.isLt
  exact eq ▸ aux 3 le_rfl (fun _ => false)

theorem column_hull (p : Corner → X) (i) (hx : x ∈ Icc a b) :
    column p x i ∈ convexHull ℝ (range fun u => column p (node a b u) i) :=
  transfer (col_separate p i) hx (convex_convexHull _ _) fun u =>
    subset_convexHull _ _ (mem_range_self u)

theorem column_edges (p : Corner → X) (i) (hx : x ∈ cube) :
    column p x i ∈ convexHull ℝ (range fun u => column p (corner u) i) := by
  have t := column_hull p i (show x ∈ Icc (0:X) 1 from hx)
  have eq : node 0 1 = corner := by
    funext u j
    rfl
  rwa [eq] at t

def mixed (p : Corner → X) (x y z : X) := det (column p x 0) (column p y 1) (column p z 2)

theorem box_lower {r : ℝ} (hx : x ∈ Icc a b)
    (test : ∀ u v w, r ≤ mixed p (node a b u) (node a b v) (node a b w)) :
    r ≤ jac p x := by
  have prop {l : X → ℝ} (i) (lin : ∀ x y : X, ∀ s t : ℝ,
      l (s • x + t • y) = s*l x+t*l y)
      (k : ∀ u, r ≤ l (column p (node a b u) i)) : r ≤ l (column p x i) := by
    have cv : Convex ℝ {z | r ≤ l z} := by
      intro u hu v hv s t hs ht sum
      change r ≤ l _
      rw [lin]
      exact (show r = s*r + t*r by rw [← add_mul,sum,one_mul]).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht))
    exact transfer (col_separate p i) hx cv k
  apply prop (l:=fun z => det z (column p x 1) (column p x 2)) 0
  · intros; simp [det]; ring
  intro u
  apply prop (l:=fun z => det (column p (node a b u) 0) z (column p x 2)) 1
  · intros; simp [det]; ring
  intro v
  apply prop (l:=fun z => det (column p (node a b u) 0) (column p (node a b v) 1) z) 2
  · intros; simp [det]; ring
  exact test u v

def EdgeBound (p : Corner → X) (M : ℝ) : Prop :=
  ∀ u i j, |(p (flip u i)-p u) j| ≤ M

theorem length_bound {M : ℝ} (pos : 0 < M) (h : EdgeBound p M) (hx : x ∈ cube) (i) :
    len (column p x i) ≤ 2*M := by
  let S := Icc (fun _ : Fin 3 => -M) (fun _ => M)
  have hit (u : Corner) : column p (corner u) i ∈ S := by
    have bd (j) : |column p (corner u) i j| ≤ M := by
      rcases column_edge p u i with e|e
      · rw [e]
        exact h u i j
      · rw [e,Pi.neg_apply,abs_neg]
        exact h u i j
    exact ⟨fun j => (abs_le.mp (bd j)).1,fun j => (abs_le.mp (bd j)).2⟩
  have sub : convexHull ℝ (range fun u => column p (corner u) i) ⊆ S :=
    convexHull_min (range_subset_iff.mpr hit) (convex_Icc _ _)
  have mem := sub (column_edges p i hx)
  have sq (j) : (column p x i j)^2 ≤ M^2 := by
    have a : -M ≤ column p x i j := mem.1 j
    have b : column p x i j ≤ M := mem.2 j
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
  exact (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith [sq 0,sq 1,sq 2]⟩

end
end PolyHex.Prescribed.Unnumbered.SJ.Bounds
