import Viewpoint
import PlaneProjection

namespace PolyHex.Prescribed.Unnumbered.Lift.View
open Set Cubical
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}

structure Sight (D : Diagram P B Q) where
  v : Y
  clear : v ∈ D.clear
  outside : D.roof.gap v < 0

namespace Sight
variable {D : Diagram P B Q} (s : Sight D)

noncomputable def height := D.roof.weight s.v
noncomputable def value (i : Side P Q) := (D.cut i).weight s.v

theorem member (z) : z ∈ Q ↔ 1 ≤ s.height z ∧ ∀ i, s.value i z ≤ 1 := by
  simp only [D.mem,height,value,D.roof.lower s.v s.outside,
    fun i => (D.cut i).upper s.v (s.clear i)]

theorem wall (i : Side P Q) (z) : z ∈ i.val ↔ z ∈ Q ∧ s.value i z = 1 := by
  rw [D.same i]
  change (z ∈ Q ∧ (D.cut i).gap z = 0) ↔ _
  rw [value,(D.cut i).weight_one _ (s.clear i).ne']

theorem roof (z) : z ∈ top P ↔ z ∈ Q ∧ s.height z = 1 := by
  rw [D.eq]
  change (z ∈ Q ∧ D.roof.gap z = 0) ↔ _
  rw [height,D.roof.weight_one _ s.outside.ne]

theorem constant (x) : s.height (base x) = 1 :=
  (D.roof.weight_one _ s.outside.ne _).mpr (D.flat x)

theorem input (x) : x ∈ P ↔ ∀ i, s.value i (base x) ≤ 1 := by
  rw [← base_mem,s.roof,s.member,s.constant]
  simp

theorem add_direction (a : Plane) (x z : Y) :
    a.weight s.v (z+(x-s.v)) = a.weight s.v z + a.weight s.v x := by
  simp only [Plane.weight,show z+(x-s.v)-s.v = z-s.v+(x-s.v) by abel,map_add,add_div]

/-- A nonpositive value in every lateral inequality would give an
unbounded ray, even when the base point is outside the designated face. -/
theorem positive (x) : ∃ i, 0 < s.value i (base x) := by
  by_contra! h
  obtain ⟨z,m,b⟩ := D.poly.1.2.1.exists_isMaxOn
    (D.poly.1.1.mono interior_subset) (D.roof.weight_cont s.v).continuousOn
  let y := z + (base x-s.v)
  have g : s.height y = s.height z+1 := by
    rw [← s.constant x]
    exact s.add_direction _ _ _
  obtain ⟨a,c⟩ := (s.member z).mp m
  have r : y ∈ Q := by
    refine (s.member y).mpr ⟨by linarith,fun i => ?_⟩
    have e : s.value i y = s.value i z + s.value i (base x) := s.add_direction _ _ _
    linarith only [e,c i,h i]
  have u : s.height y ≤ s.height z := b r
  linarith

def region (i : Side P Q) :=
  {x | x ∈ P ∧ ∀ j, s.value j (base x) ≤ s.value i (base x)}

theorem covers (x) (h : x ∈ P) : ∃ i, x ∈ s.region i := by
  classical
  letI := D.sides_finite
  letI := Fintype.ofFinite (Side P Q)
  obtain ⟨a,_⟩ := s.positive x
  obtain ⟨i,_,e⟩ := Finset.exists_max_image Finset.univ
    (fun a => s.value a (base x)) ⟨a,Finset.mem_univ _⟩
  exact ⟨i,h,fun j => e j (Finset.mem_univ j)⟩

theorem active {i x} (h : x ∈ s.region i) : 0 < s.value i (base x) := by
  obtain ⟨j,a⟩ := s.positive x
  exact a.trans_le (h.2 j)

theorem at_edge {i x} (h : x ∈ s.region i) (g : x ∈ frontier P) :
    s.value i (base x) = 1 := by
  obtain ⟨j,t⟩ := D.edge g
  have e : s.value j (base x) = 1 := ((D.cut j).weight_one _ (s.clear j).ne' _).mpr t
  exact le_antisymm ((s.input _).mp h.1 i) (e.symm.trans_le (h.2 j))

end Sight
end PolyHex.Prescribed.Unnumbered.Lift.View
