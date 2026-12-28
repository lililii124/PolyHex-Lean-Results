import FreeMaximum
import SharedPlane

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

namespace Across

/-- One affine change across a cut of the cell adjacency graph. More than one
    contact may cross the cut, provided all of them use the same plane. -/
def Cut (A D : ↥C) : Prop :=
  ∃ side : ↥C → Bool, ∃ l : X → ℝ, Aff l ∧ side A = false ∧ side D = true ∧
    ∀ U V : ↥C, Facet U.val (U.val ∩ V.val) → side U = false → side V = true →
      (∀ x ∈ U.val ∩ V.val, l x = 0) ∧ (∀ x ∈ U.val, x ∉ V.val → l x < 0) ∧
      (∀ x ∈ V.val, x ∉ U.val → 0 < l x)

theorem cut_of_bridge (m : Mesh K B C) {A D : ↥C} (e : Facet A.val (A.val ∩ D.val))
    (p : Bridge A D) : Cut A D := by
  obtain ⟨s,a,d,onlyCut⟩ := p
  obtain ⟨l,h,u,v,w⟩ := plane m e
  refine ⟨s,l,h,a,d,?_⟩
  intro U V f i j
  rcases onlyCut U V f (by rw [i,j]; decide) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,v,w⟩
  · simp [i] at d

theorem weak (m : Mesh K B C) {A D : ↥C} (p : Cut A D) :
    ∃ L : ↥C → X → ℝ, (∀ U, Aff (L U)) ∧
      (∀ U V : ↥C, Facet U.val (U.val ∩ V.val) →
        ∀ x ∈ U.val ∩ V.val, L U x = L V x) ∧
      (∀ U V : ↥C, Facet U.val (U.val ∩ V.val) →
        ∀ x ∈ V.val, x ∉ U.val → L U x ≤ L V x) ∧
      ∀ x ∈ D.val, x ∉ A.val → Facet A.val (A.val ∩ D.val) → L A x < L D x := by
  obtain ⟨s,l,h,a,d,g⟩ := p
  let L := fun U : ↥C => if s U then l else fun _ : X => (0:ℝ)
  have hit (U V : ↥C) (f : Facet U.val (U.val ∩ V.val)) (x : X) (hx : x ∈ V.val) :
      (x ∈ U.val → L U x = L V x) ∧ (x ∉ U.val → L U x ≤ L V x) := by
    cases i : s U <;> cases j : s V
    · simp [L,i,j]
    · obtain ⟨eq,_,gt⟩ := g U V f i j
      simp only [L,i,j,Bool.false_eq_true,if_false,if_true]
      exact ⟨fun k => (eq x ⟨k,hx⟩).symm,fun k => (gt x hx k).le⟩
    · obtain ⟨eq,lt,_⟩ := g V U (other m f) j i
      simp only [L,i,j,Bool.false_eq_true,if_false,if_true]
      exact ⟨fun k => eq x ⟨hx,k⟩,fun k => (lt x hx k).le⟩
    · simp [L,i,j]
  refine ⟨L,?_,fun U V f x hx => (hit U V f x hx.2).1 hx.1,
    fun U V f x hx => (hit U V f x hx).2,?_⟩
  · intro U
    dsimp only [L]
    split
    · exact h
    exact zero_aff
  intro x hx miss f
  simpa only [L,a,d,Bool.false_eq_true,if_false,if_true] using (g A D f a d).2.2 x hx miss

theorem cut_rise (m : Mesh K B C)
    (cuts : ∀ A D : ↥C, Facet A.val (A.val ∩ D.val) → Cut A D) : ∃ L : ↥C → X → ℝ, Rise L := by
  classical
  choose L h same le lt using fun j : Joint C =>
    weak m (cuts j.val.1 j.val.2 j.property)
  refine ⟨fun A x => ∑ j, L j A x,?_,?_,?_⟩
  · intro A
    refine ⟨continuous_finset_sum _ (fun j _ => (h j A).1),?_⟩
    intro x y a b sum
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (h j A).2 _ _ _ _ sum
  · intro U V f x hx
    exact Finset.sum_congr rfl fun j _ => same j U V f x hx
  · intro U V f x hx miss
    exact Finset.sum_lt_sum (fun j _ => le j U V f x hx miss)
      ⟨⟨(U,V),f⟩,Finset.mem_univ _,lt ⟨(U,V),f⟩ x hx miss f⟩

theorem forest_coherent (d : Domain K) (cv : Convex ℝ K) (m : Mesh K B C) (p : Forest C) :
    ∃ h, Coherent K C h := by
  obtain ⟨_,r⟩ := cut_rise m (fun A D e => cut_of_bridge m e (p A D e))
  exact r.realize m cv d

end Across

end PolyHex.Prescribed.Unnumbered.Lift
