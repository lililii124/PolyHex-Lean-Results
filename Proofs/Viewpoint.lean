import FacetSystem

namespace PolyHex.Prescribed.Unnumbered.Lift.View
open Set Cubical
variable {P : Set X} {Q : Set Y} {B : Finset Tuple}

def base (x : X) : Y := (x,0)

theorem base_cont : Continuous base := continuous_id.prod_mk continuous_const

theorem base_mix (x y : X) (r s : ℝ) :
    base (r • x + s • y) = r • base x + s • base y := by
  ext <;> simp [base]

theorem base_mem (x) : base x ∈ top P ↔ x ∈ P := by
  rw [top,mem_graph]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

namespace Diagram
variable (D : Diagram P B Q)

theorem level {x} (h : x ∈ P) : base x ∈ Q ∧ D.roof.gap (base x) = 0 :=
  D.eq.subset ((base_mem x).mpr h)

theorem flat (x) : D.roof.gap (base x) = 0 := by
  obtain ⟨o,p⟩ := interior_point D.input.1
  obtain ⟨y,h,r,s,a,b,t,e⟩ := FacetGeometry.near_point isOpen_interior p x
  have zero := (D.level (interior_subset h)).2
  rw [← e,base_mix,D.roof.mix _ _ _ _ t,(D.level (interior_subset p)).2,mul_zero,zero_add] at zero
  exact (mul_eq_zero.mp zero).resolve_left b.ne'

include D in
theorem subset {i : Side P Q} {o} (a : o ∈ interior P) (b : base o ∈ i.val) :
    top P ⊆ i.val := by
  let U := P ∩ base ⁻¹' i.val
  have e : IsExtreme ℝ P U := by
    refine ⟨inter_subset_left,?_⟩
    rintro x hx y hy z hz ⟨r,s,p,q,t,f⟩
    have edge : base z ∈ openSegment ℝ (base x) (base y) :=
      ⟨r,s,p,q,t,(base_mix x y r s).symm.trans (congrArg base f)⟩
    have hit := i.property.1.1.2.2.2.2 (D.level hx).1 (D.level hy).1 hz.2 edge
    exact ⟨⟨hx,hit.1⟩,⟨hy,hit.2⟩⟩
  have same := FacetGeometry.extreme_interior e a ⟨interior_subset a,b⟩
  rintro _ ⟨x,h,rfl⟩
  exact (same.symm.subset h).2

theorem strict {o} (a : o ∈ interior P) (i : Side P Q) :
    0 < (D.cut i).gap (base o) := by
  have h := (D.level (interior_subset a)).1
  refine lt_of_le_of_ne ((D.valid i).1 _ h) fun eq => ?_
  have m : base o ∈ i.val := (D.same i).symm.subset ⟨h,eq.symm⟩
  exact i.property.2 (D.poly.2.1.2 _ i.property.1.1 (D.subset a m)).symm

def clear := {z | ∀ i, 0 < (D.cut i).gap z}

theorem clear_open : IsOpen D.clear := by
  letI := D.sides_finite
  rw [clear,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (D.cut i).cont

theorem edge {x} (h : x ∈ frontier P) : ∃ i, (D.cut i).gap (base x) = 0 := by
  by_contra! all
  have m := D.input.1.compact.isClosed.frontier_subset h
  have hit : base x ∈ D.clear := fun i =>
    lt_of_le_of_ne ((D.valid i).1 _ (D.level m).1) (Ne.symm (all i))
  have sub : base ⁻¹' D.clear ⊆ P := by
    intro y hy
    have e := D.flat y
    have t := (D.mem (base y)).mpr ⟨e.ge,fun i => (hy i).le⟩
    exact (base_mem y).mp (D.eq.symm.subset ⟨t,e⟩)
  exact h.2 (interior_maximal sub (D.clear_open.preimage base_cont) hit)

theorem eye : ∃ v ∈ D.clear, D.roof.gap v < 0 := by
  obtain ⟨o,a⟩ := interior_point D.input.1
  obtain ⟨p,hp⟩ := D.poly.1.1
  let z := (2:ℝ) • base o + (-1:ℝ) • p
  have neg : D.roof.gap z < 0 := by
    unfold z
    rw [D.roof.mix _ _ _ _ (by norm_num),D.flat]
    linarith only [D.main.2 p hp]
  obtain ⟨v,c,r,s,p',q',e,f⟩ := near D.clear_open (show base o ∈ D.clear from D.strict a) z
  refine ⟨v,c,?_⟩
  rw [← f,D.roof.mix _ _ _ _ e,D.flat,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg q' neg

end Diagram
end PolyHex.Prescribed.Unnumbered.Lift.View
