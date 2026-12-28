import SweepIncidence

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

open scoped Classical

noncomputable def live (t : Refined Q diag T) : Finset (X × X) :=
  Finset.univ.biUnion (sideArcs t)

noncomputable def mates (t : Refined Q diag T) (v : X) : Finset X :=
  ((live t).filter (fun a => a.1 = v)).image Prod.snd

theorem total (t : Refined Q diag T) : (live t).card ≤ 512 * t.Extra.ncard := by
  calc
    _ ≤ ∑ j, (sideArcs t j).card := Finset.card_biUnion_le
    _ ≤ ∑ j, 128 * (sidePoints t j).card := Finset.sum_le_sum (fun i _ => side_budget t i)
    _ ≤ _ := by rw [← Finset.mul_sum]; have h := all_points t; omega

theorem few_mates (t : Refined Q diag T) (pos : t.Extra.Nonempty) :
    ∃ v ∈ t.Extra, (mates t v).card ≤ 512 := by
  let E := t.finite_extra.toFinset
  have ne : E.Nonempty := by
    obtain ⟨x,m⟩ := pos
    exact ⟨x,t.finite_extra.mem_toFinset.mpr m⟩
  by_contra! h
  have small : (∑ _v ∈ E, 512) < (live t).card := by
    calc
      _ < ∑ v ∈ E, (mates t v).card := Finset.sum_lt_sum_of_nonempty ne
        (fun v m => h v (t.finite_extra.mem_toFinset.mp m))
      _ ≤ ∑ v ∈ E, ((live t).filter (fun a => a.1 = v)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ _ := by
        rw [Finset.sum_card_fiberwise_eq_card_filter (live t) E Prod.fst]
        exact Finset.card_filter_le _ _
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at small
  have b := total t
  rw [ncard_eq_toFinset_card _ t.finite_extra] at b
  exact (not_lt_of_ge b) small

theorem old_mate (hv : v ∈ t.Extra) (g : t.Patches v) (a : Refined.Through Q diag v)
    (k : Fin (g a).count) (i : Fin 3) : (g a).vertices k i ∈ mates t v := by
  let y := (g a).vertices k i
  have z : y ∈ t.rim v := (g a).old k (mem_range_self i)
  have l : y ∈ Q.triangle diag a.val := (g a).sub k (subset_convexHull ℝ _ (mem_range_self i))
  have w : (v,y) ∈ live t := by
    have ⟨j,b,e,_⟩ := hv
    have m : v ∈ nodes t a.val := ⟨a.property,j,b,e⟩
    exact Finset.mem_biUnion.mpr ⟨a.val,Finset.mem_univ _,side_arcs.mpr ⟨⟨m,z,l⟩,hv⟩⟩
  exact Finset.mem_image.mpr ⟨(v,y),Finset.mem_filter.mpr ⟨w,rfl⟩,rfl⟩

end PolyHex.Prescribed.Unnumbered.Sweep
