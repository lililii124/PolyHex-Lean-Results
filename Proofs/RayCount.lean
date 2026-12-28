import IdentifyRegion

namespace PolyHex.Prescribed.Unnumbered.Ray
open Set Cubical
variable {K : Set X} {p : ℝ → X}

/-- Each encounter is a transverse crossing. Simultaneous contacts with
several coplanar faces give just one encounter. -/
def Crosses (K : Set X) (p : ℝ → X) :=
  ∀ t : ℝ, 0 < t → p t ∈ frontier K → ∀ U : Set ℝ, IsOpen U → t ∈ U →
    ∃ a ∈ U, ∃ b ∈ U, a < t ∧ t < b ∧ ¬(p a ∈ K ↔ p b ∈ K)

theorem interval (d : Domain K) (cp : Continuous p) {a b : ℝ} (ab : a ≤ b)
    (e : ∀ t ∈ Icc a b, p t ∉ frontier K) : p a ∈ K ↔ p b ∈ K :=
  Decode.constant d.compact.isClosed (isPreconnected_Icc.image p cp.continuousOn)
    (fun _ ⟨t,m,eq⟩ => eq ▸ e t m)
    (mem_image_of_mem p (left_mem_Icc.mpr ab)) (mem_image_of_mem p (right_mem_Icc.mpr ab))

theorem count (d : Domain K) (cp : Continuous p) (cross : Crosses K p)
    (out : ∀ t, ∃ b, t < b ∧ p b ∉ K) (S : Finset ℝ)
    {r : ℝ} (r0 : 0 ≤ r) (fr : p r ∉ frontier K)
    (hits : ∀ t, t ∈ S ↔ r < t ∧ p t ∈ frontier K) : p r ∈ K ↔ S.card % 2 = 1 := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · let t := S.min' ne
      have mt : t ∈ S := S.min'_mem ne
      have lt (x) (h : x ∈ S.erase t) : t < x :=
        lt_of_le_of_ne (S.min'_le x (Finset.mem_of_mem_erase h)) (Finset.ne_of_mem_erase h).symm
      obtain ⟨rt,hit⟩ := (hits t).mp mt
      let U := Ioi r ∩ ⋂ x : ↥(S.erase t), Iio x.val
      have op : IsOpen U := isOpen_Ioi.inter (isOpen_iInter_of_finite fun _ => isOpen_Iio)
      have m : t ∈ U := ⟨rt,mem_iInter.mpr (fun x => lt _ x.property)⟩
      obtain ⟨a,ha,b,hb,at',tb,flip⟩ := cross t (r0.trans_lt rt) hit U op m
      have ra : r < a := ha.1
      have rb : r < b := hb.1
      have before : p r ∈ K ↔ p a ∈ K := by
        refine interval d cp ra.le ?_
        intro y hy f
        rcases hy.1.eq_or_lt with e|l
        · exact fr (e.symm ▸ f)
        · exact not_le_of_gt (hy.2.trans_lt at') (S.min'_le y ((hits y).mpr ⟨l,f⟩))
      have avoid : p b ∉ frontier K := by
        intro f
        have v : b ∈ S.erase t := Finset.mem_erase.mpr ⟨tb.ne',(hits b).mpr ⟨rb,f⟩⟩
        exact (lt_irrefl b) (mem_iInter.mp hb.2 ⟨b,v⟩)
      have next : ∀ y, y ∈ S.erase t ↔ b < y ∧ p y ∈ frontier K := by
        intro y
        constructor
        · intro v
          exact ⟨mem_iInter.mp hb.2 ⟨y,v⟩,((hits y).mp (Finset.mem_of_mem_erase v)).2⟩
        · rintro ⟨l,f⟩
          exact Finset.mem_erase.mpr ⟨(tb.trans l).ne',(hits y).mpr ⟨rb.trans l,f⟩⟩
      have after := ih (S.erase t) (Finset.erase_ssubset mt) (r0.trans rb.le) avoid next
      rw [← before,after] at flip
      have sz := Finset.card_erase_add_one mt
      by_cases yes : p r ∈ K
      · have no : (S.erase t).card % 2 ≠ 1 := fun e => flip (iff_of_true yes e)
        exact iff_of_true yes (by omega)
      · have ok : (S.erase t).card % 2 = 1 := by_contra fun e => flip (iff_of_false yes e)
        exact iff_of_false yes (by omega)
    · obtain ⟨b,ltb,outside⟩ := out r
      have no : p r ∉ K := by
        apply mt (interval d cp ltb.le ?_).mp outside
        intro t ht f
        rcases ht.1.eq_or_lt with e|l
        · exact fr (e.symm ▸ f)
        · exact ne ⟨t,(hits t).mpr ⟨l,f⟩⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
      exact iff_of_false no (by decide)

end PolyHex.Prescribed.Unnumbered.Ray
