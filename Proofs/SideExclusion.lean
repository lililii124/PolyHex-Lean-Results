import GateTriangles
import ShownSides

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (p : Plan Q)

theorem no_cross {i b} {v : BatchId F} {W : Set X} (d : Domain K)
    (ne : owner i b ≠ v) (sub : W ⊆ p.block v)
    (r : Reading) (z : X) (eq : p.block (owner i b) = peak z (Q.quad (p.index i b)).body)
    (cv : Convex ℝ W) (ex : IsExtreme ℝ (p.block (owner i b)) W) :
    let x := orderedBase (Q.quad (p.index i b)) r z
    (x 0 ∈ W → x 2 ∉ W) ∧ (x 1 ∈ W → x 3 ∉ W) := by
  let g := Q.quad (p.index i b)
  let x := orderedBase g r z
  have mem (j) : x j ∈ p.block (owner i b) := by
    rw [eq,← ordered_body _ r]
    exact subset_convexHull ℝ _ (mem_range_self j)
  obtain ⟨y,ac,bd⟩ := ordered_cross g r z
  have miss (hy : y ∈ W) : False := by
    obtain ⟨a,c⟩ := ex.2 (mem 0) (mem 2) hy ac
    obtain ⟨f,s⟩ := ex.2 (mem 1) (mem 3) hy bd
    apply ne
    symm
    apply p.base_owner d
    refine Subset.trans ?_ sub
    apply convexHull_min _ cv
    rintro _ ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ := (by decide : ∀ r k, ∃ j, readAt r j = k) r k
    fin_cases j
    · exact a
    · exact f
    · exact c
    · exact s
  exact ⟨fun a c => miss (cv.segment_subset a c (openSegment_subset_segment ℝ _ _ ac)),
    fun b d => miss (cv.segment_subset b d (openSegment_subset_segment ℝ _ _ bd))⟩

theorem skip {u v w : BatchId F} (d : Domain K) (ne : u ≠ v) (off : ¬ Joined u v)
    (hit : Joined u w) {t : Fin 3 → X}
    (rank : AffineIndependent ℝ t) (eq : p.block u ∩ p.block w = Tri t) :
    ¬ Tri t ⊆ p.block u ∩ p.block v := by
  intro m
  have e := p.neighbor d rank u w v (eq.symm.subset.trans inter_subset_left)
    (eq.symm.subset.trans inter_subset_right) (m.trans inter_subset_right) hit.distinct ne
  exact off (e ▸ hit)

private theorem missing {W : Set X} (cv : Convex ℝ W) {t : Fin 3 → X}
    (no : ¬ Tri t ⊆ W) : t 0 ∈ W → t 1 ∈ W → t 2 ∉ W := by
  intro a b c
  apply no
  apply convexHull_min _ cv
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact a
  · exact b
  · exact c

variable {p} (D : p.Charts)

theorem on_block (d : Domain K) (u) : (patches D u).P = p.block u := carrier D d _ _

theorem intact (d : Domain K) (u v) (ne : u ≠ v) (off : ¬ Joined u v) :
    (patches D u).FaceAt (p.block u ∩ p.block v) := by
  have cv := (p.block_convex u).inter (p.block_convex v)
  have ex := p.block_meet d u v
  have ex' : IsExtreme ℝ (patches D u).P (p.block u ∩ p.block v) := by
    rw [on_block D d]
    exact ex
  obtain ⟨i,k⟩ := u
  have a := ranks (p.passage_a i).1
  have b := ranks (p.passage_b i).1
  have st := p.start_gate d i
  have md := p.mid_gate d i
  have fn := p.finish_gate i
  unfold alpha at st md
  unfold beta at md fn
  fin_cases k
  · have outside := p.skip d ne off (Or.inl (.start i)) a.1 st.1
    rw [st.2] at outside
    have h := p.no_cross (i := i) (b := false) d ne inter_subset_right
      (p.order.reading (i,false)) p.f.z rfl cv ex
    exact (sidesPA (D i).l).keep cv ex' (missing cv outside) h.1 h.2
  · have s := p.skip d ne off (Or.inr (.start i)) a.1 ((inter_comm _ _).trans st.1)
    have t := p.skip d ne off (Or.inl (.middle i)) a.2 md.1
    exact (sidesTA (D i).a).keep cv ex' (missing cv s) (missing cv t)
  · have s := p.skip d ne off (Or.inr (.middle i)) a.2 ((inter_comm _ _).trans md.1)
    rw [md.2] at s
    have t := p.skip d ne off (Or.inl (.finish i)) b.2 fn.1
    exact (sidesTB (D i).b).keep cv ex' (missing cv s) (missing cv t)
  · have outside := p.skip d ne off (Or.inr (.finish i)) b.2 ((inter_comm _ _).trans fn.1)
    rw [fn.2] at outside
    have h := p.no_cross (i := i) (b := true) d ne inter_subset_right
      (reverse (p.order.reading (i,true))) (p.mid i) rfl cv ex
    exact (sidesPA (D i).r).keep cv ex' (missing cv outside) h.1 h.2
  · exact LocalScheme.Patch.ordinary_face (p.plain_place i false).1 ex'
  · exact LocalScheme.Patch.ordinary_face (p.plain_place i true).1 ex'

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
