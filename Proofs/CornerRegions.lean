import ConeCorner

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K B : Set X} {p : X} {A : Set (X →ₗ[ℝ] ℝ)}

def high (A : Set (X →ₗ[ℝ] ℝ)) (p : X) := {x | ∀ L ∈ A, L p < L x}
def low (A : Set (X →ₗ[ℝ] ℝ)) (p : X) := {x | ∀ L ∈ A, L x < L p}
def outside (A : Set (X →ₗ[ℝ] ℝ)) (p : X) := {x | ∃ L ∈ A, L x < L p}

theorem high_open (f : A.Finite) (p : X) : IsOpen (high A p) := by
  have e : high A p = ⋂ L ∈ A, {x | L p < L x} := by ext; simp [high]
  rw [e]
  exact f.isOpen_biInter (fun L _ => isOpen_lt continuous_const L.continuous_of_finiteDimensional)

theorem low_open (f : A.Finite) (p : X) : IsOpen (low A p) := by
  have e : low A p = ⋂ L ∈ A, {x | L x < L p} := by ext; simp [low]
  rw [e]
  exact f.isOpen_biInter (fun L _ => isOpen_lt L.continuous_of_finiteDimensional continuous_const)

theorem above (L : X →ₗ[ℝ] ℝ) {x y z : X} {c : ℝ}
    (a : c ≤ L y) (b : c < L z) (line : x ∈ openSegment ℝ y z) : c < L x := by
  obtain ⟨r,s,hr,hs,t,rfl⟩ := line
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left a hr.le,mul_lt_mul_of_pos_left b hs,
    congrArg (fun r => r*c) t]

theorem below (L : X →ₗ[ℝ] ℝ) {x y z : X} {c : ℝ}
    (a : L y ≤ c) (b : L z < c) (line : x ∈ openSegment ℝ y z) : L x < c :=
  neg_lt_neg_iff.mp (above (-L) (neg_le_neg a) (neg_lt_neg b) line)

theorem approach (o : IsOpen B) (m : p ∈ B) {w : X} (good : ∀ L ∈ A, 0 < L w) :
    p ∈ closure (B ∩ high A p) ∧ p ∈ closure (B ∩ low A p) := by
  have a : openSegment ℝ p (p+w) ⊆ high A p := by
    intro x hx L l
    exact above L le_rfl (by rw [map_add]; exact lt_add_of_pos_right _ (good L l)) hx
  have b : openSegment ℝ p (p-w) ⊆ low A p := by
    intro x hx L l
    exact below L le_rfl (by rw [map_sub]; exact sub_lt_self _ (good L l)) hx
  exact ⟨o.inter_closure ⟨m,closure_mono a (segment_subset_closure_openSegment
    (left_mem_segment ℝ p (p+w)))⟩,o.inter_closure ⟨m,closure_mono b
    (segment_subset_closure_openSegment (left_mem_segment ℝ p (p-w)))⟩⟩

theorem high_convex (A : Set (X →ₗ[ℝ] ℝ)) (p : X) : Convex ℝ (high A p) := by
  intro x hx y hy a b ha hb e L m
  exact convex_halfSpace_gt L.isLinear (L p) (hx L m) (hy L m) ha hb e

theorem outside_connected (cv : Convex ℝ B) (ne : (B ∩ low A p).Nonempty) :
    IsPreconnected (B ∩ outside A p) := by
  obtain ⟨w,h,t⟩ := ne
  apply isPreconnected_of_forall_pair
  rintro x ⟨a,L,l,b⟩ y ⟨c,M,r,d⟩
  have inc (N : X →ₗ[ℝ] ℝ) (n : N ∈ A) :
      B ∩ {z | N z < N p} ⊆ B ∩ outside A p :=
    fun _ g => ⟨g.1,N,n,g.2⟩
  exact ⟨_,union_subset (inc L l) (inc M r),Or.inl ⟨a,b⟩,Or.inr ⟨c,d⟩,
    IsPreconnected.union w ⟨h,t L l⟩ ⟨h,t M r⟩
      (cv.inter (convex_halfSpace_lt L.isLinear _)).isPreconnected
      (cv.inter (convex_halfSpace_lt M.isLinear _)).isPreconnected⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
