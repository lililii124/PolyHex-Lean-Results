import SightValues

namespace PolyHex.Prescribed.Unnumbered.Lift.View.Sight
open Set Cubical
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}
variable {D : Diagram P B Q} (s : Sight D) (i : Side P Q)

theorem mix (x y : X) (a b : ℝ) (e : a+b=1) :
    s.value i (base (a • x + b • y)) =
      a * s.value i (base x) + b * s.value i (base y) := by
  rw [base_mix]
  exact (D.cut i).weight_mix s.v _ _ a b e

theorem cont : Continuous (fun x => s.value i (base x)) :=
  ((D.cut i).weight_cont s.v).comp base_cont

theorem convex : Convex ℝ (s.region i) := by
  intro x hx y hy a b r t e
  refine ⟨D.input.2.2.1 hx.1 hy.1 r t e,fun j => ?_⟩
  rw [s.mix j _ _ _ _ e,s.mix i _ _ _ _ e]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) r)
    (mul_le_mul_of_nonneg_left (hy.2 j) t)

theorem compact : IsCompact (s.region i) := by
  change IsCompact (P ∩ {x | ∀ j, s.value j (base x) ≤ s.value i (base x)})
  rw [setOf_forall]
  exact D.input.1.compact.inter_right (isClosed_iInter fun j =>
    isClosed_le (s.cont j) (s.cont i))

theorem front {z} (m : z ∈ i.val) :
    1 ≤ s.height z ∧ s.value i z = 1 ∧ ∀ j, s.value j z ≤ 1 := by
  obtain ⟨h,a⟩ := (s.wall i z).mp m
  exact ⟨((s.member z).mp h).1,a,((s.member z).mp h).2⟩

theorem onto_base : MapsTo (D.roof.project s.v) i.val (top (s.region i)) := by
  intro z hz
  obtain ⟨a,b,c⟩ := s.front i hz
  let y := D.roof.project s.v z
  have p : 0 < s.height z := zero_lt_one.trans_le a
  have f : s.height y = 1 :=
    (D.roof.projected D.roof s.v z).trans (inv_mul_cancel₀ p.ne')
  have v (j) : s.value j y = (s.height z)⁻¹ * s.value j z :=
    D.roof.projected (D.cut j) s.v z
  have high (j) : s.value j y ≤ s.value i y := by
    rw [v,v,b]
    exact mul_le_mul_of_nonneg_left (c j) (inv_pos.mpr p).le
  have low : s.value i y ≤ 1 := by
    rw [v,b,mul_one]
    exact inv_le_one_of_one_le₀ a
  have hit : y ∈ top P := (s.roof _).mpr
    ⟨(s.member _).mpr ⟨f.ge,fun j => (high j).trans low⟩,f⟩
  obtain ⟨x,hx,e⟩ := hit
  change base x = y at e
  exact ⟨x,⟨hx,fun j => by rw [e]; exact high j⟩,e⟩

theorem onto_wall : MapsTo ((D.cut i).project s.v) (top (s.region i)) i.val := by
  rintro _ ⟨x,hx,rfl⟩
  let t := s.value i (base x)
  let y := (D.cut i).project s.v (base x)
  have p : 0 < t := s.active hx
  have f : s.height y = t⁻¹ * s.height (base x) := (D.cut i).projected D.roof s.v _
  have v (j) : s.value j y = t⁻¹ * s.value j (base x) :=
    (D.cut i).projected (D.cut j) s.v _
  have eq : s.value i y = 1 := (v i).trans (inv_mul_cancel₀ p.ne')
  refine (s.wall i y).mpr ⟨(s.member y).mpr ⟨?_,fun j => ?_⟩,eq⟩
  · rw [f,s.constant,mul_one,one_le_inv₀ p]
    exact (s.input _).mp hx.1 i
  · rw [v,← eq,v i]
    exact mul_le_mul_of_nonneg_left (hx.2 j) (inv_pos.mpr p).le

end PolyHex.Prescribed.Unnumbered.Lift.View.Sight
