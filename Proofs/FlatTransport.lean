import ReflexHex
import Visibility

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}

def Patch (K U : Set X) (p : X) (A : Set (X →ₗ[ℝ] ℝ)) : Prop :=
  IsOpen U ∧ A.Finite ∧ (∀ L ∈ A, L ≠ 0) ∧
    ∀ z ∈ U ∩ frontier K, ∃ L ∈ A, L z = L p

theorem family {α : Type} [TopologicalSpace α] {f g : α → X} (a : Continuous f) (b : Continuous g)
    (o : IsOpen U) : IsOpen {x | segment ℝ (f x) (g x) ⊆ U} := by
  let l : α × ℝ → X := fun q => (1-q.2) • f q.1 + q.2 • g q.1
  have c : Continuous l := ((continuous_const.sub continuous_snd).smul
    (a.comp continuous_fst)).add (continuous_snd.smul (b.comp continuous_fst))
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x h
  have sub : ({x} : Set α) ×ˢ Icc (0:ℝ) 1 ⊆ l ⁻¹' U := by
    rintro ⟨y,t⟩ ⟨(rfl : y = x),ht,lt⟩
    exact h ⟨1-t,t,sub_nonneg.mpr lt,ht,sub_add_cancel _ _,rfl⟩
  obtain ⟨V,W,j,_,v,w,incl⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc (o.preimage c) sub
  refine ⟨V,?_,j,v rfl⟩
  rintro y hy _ ⟨r,t,hr,ht,e,rfl⟩
  have eq : r = 1-t := eq_sub_of_add_eq e
  rw [eq]
  exact incl (show (y,t) ∈ V ×ˢ W from ⟨hy,w ⟨ht,by linarith⟩⟩)

theorem tube {f g : X → X} (a : Continuous f) (b : Continuous g)
    (o : IsOpen U) : IsOpen {x | segment ℝ (f x) (g x) ⊆ U} := family a b o

variable {A : Set (X →ₗ[ℝ] ℝ)}

theorem drift (d : Domain K) (h : Patch K U p A) {w : X}
    (dir : ∀ L ∈ A, L w = 0) {z : X} (hz : z ∈ K) (inU : segment ℝ z (z+w) ⊆ U) :
    z+w ∈ K := by
  by_contra no
  let W := {x | segment ℝ x (x+w) ⊆ U} ∩ {x | x+w ∉ K}
  have op : IsOpen W :=
    (tube continuous_id (continuous_id.add continuous_const) h.1).inter
      (d.compact.isClosed.isOpen_compl.preimage (continuous_id.add continuous_const))
  have src : z ∈ closure (interior K) := d.solid.symm ▸ hz
  have near : (W ∩ interior K).Nonempty :=
    Nonempty.of_closure ⟨z,op.inter_closure ⟨⟨inU,no⟩,src⟩⟩
  obtain ⟨x,m,⟨leg,out⟩,ins⟩ := (Visibility.avoid_planes A h.2.1 h.2.2.1 p).exists_mem_open
    (op.inter isOpen_interior) near
  have ok : segment ℝ x (x+w) ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases b : y ∈ K
    · left
      by_contra n
      obtain ⟨L,a,e⟩ := h.2.2.2 y ⟨leg hy,subset_closure b,n⟩
      apply m L a
      obtain ⟨r,s,_,_,t,rfl⟩ := hy
      rw [map_add,map_smul,map_smul,map_add,dir L a,add_zero,← add_smul,t,one_smul] at e
      exact e
    exact Or.inr b
  have all := (convex_segment (𝕜:=ℝ) x (x+w)).isPreconnected.subset_left_of_subset_union
    isOpen_interior d.compact.isClosed.isOpen_compl
    (disjoint_left.mpr (fun _ i f => f (interior_subset i))) ok ⟨x,left_mem_segment _ _ _,ins⟩
  exact out (interior_subset (all (right_mem_segment _ _ _)))

theorem same (d : Domain K) (h : Patch K U p A) {x y : X}
    (eq : ∀ L ∈ A, L x = L y) (sub : segment ℝ x y ⊆ U) : x ∈ K ↔ y ∈ K := by
  have step {x y : X} (r : ∀ L ∈ A, L x = L y) (k : segment ℝ x y ⊆ U)
      (m : x ∈ K) : y ∈ K := by
    have dir (L) (a : L ∈ A) : L (y-x) = 0 := by rw [map_sub,r L a,sub_self]
    have t : x+(y-x) = y := add_sub_cancel _ _
    have e := drift d h dir m (by rwa [t])
    rwa [t] at e
  exact ⟨step eq sub,step (fun L a => (eq L a).symm) (by rwa [segment_symm])⟩

def Local (K : Set X) (x : X) := ∃ r : ℝ, 0 < r ∧ Convex ℝ (K ∩ Metric.ball x r)

end PolyHex.Prescribed.Unnumbered.Unbent
