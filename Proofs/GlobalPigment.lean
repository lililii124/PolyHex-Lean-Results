import BaseColors

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
open LocalScheme.Patch (ringPA ringA ringB bandEndPA bandInTA bandOutTA bandInTB bandOutTB)
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)

theorem shared_color (d : Domain K) {u v x}
    (ex : IsExtreme ℝ (p.block u ∩ p.block v) {x}) :
    (patches D u).tone x = (patches D v).tone x := by
  have l := (p.block_meet d u v).trans ex
  rw [inter_comm] at ex
  have r := (p.block_meet d v u).trans ex
  rw [← on_block D d] at l r
  exact (original_colors D d u x l).trans (original_colors D d v x r).symm

theorem tet_color (d : Domain K) {u v x}
    (hu : (patches D u).Node x) (hv : (patches D v).Node x)
    {a : Fin 4 → X} (hi : AffineIndependent ℝ a) (eq : Tet a = p.block u)
    (m : x ∈ range a) : (patches D u).tone x = (patches D v).tone x := by
  have ex := PyramidFaces.subset_extreme hi (singleton_subset_iff.mpr m)
  rw [convexHull_singleton] at ex
  have ext : IsExtreme ℝ (p.block u) {x} := eq ▸ (show IsExtreme ℝ (Tet a) {x} from ex)
  exact shared_color D d
    (ext.mono inter_subset_left (singleton_subset_iff.mpr (both_blocks D d ⟨hu.member,hv.member⟩)))

theorem gate_colors (d : Domain K) {u v x} (f : Forward u v)
    (hu : (patches D u).Node x) (hv : (patches D v).Node x) :
    (patches D u).tone x = (patches D v).tone x := by
  cases f with
  | start i =>
    have q := (D i).enter
    have hit := enter_ring D d i ⟨hu.member,hv.member⟩
    rcases hu.on_ring (ringPA (D i).l.positive) q.triangle_pos hit with ⟨j,h⟩|h
    · apply Eq.symm
      apply tet_color D d hv hu (p.passage_a i).1 (p.passage_a i).2
      have m := (q.image j).symm.trans h
      fin_cases j
      · exact ⟨0,((D i).a.vertices 0).symm.trans m⟩
      · exact ⟨2,((D i).a.vertices 2).symm.trans m⟩
      · exact ⟨1,((D i).a.vertices 1).symm.trans m⟩
    · exact (bandEndPA (D i).l.positive).agree (bandInTA (D i).a.positive) q h
  | middle i =>
    have q := (D i).middle
    have hit := middle_ring D d i ⟨hu.member,hv.member⟩
    rcases hu.on_ring (ringA (D i).a.positive).2 q.triangle_pos hit with ⟨j,h⟩|h
    · apply tet_color D d hu hv (p.passage_a i).1 (p.passage_a i).2
      fin_cases j
      · exact ⟨0,((D i).a.vertices 0).symm.trans h⟩
      · exact ⟨1,((D i).a.vertices 1).symm.trans h⟩
      · exact ⟨3,((D i).a.vertices 3).symm.trans h⟩
    · exact (bandOutTA (D i).a.positive).agree (bandInTB (D i).b.positive) q h
  | finish i =>
    have q := (D i).leave
    have hit := leave_ring D d i ⟨hu.member,hv.member⟩
    rcases hu.on_ring (ringB (D i).b.positive).2 q.triangle_pos hit with ⟨j,h⟩|h
    · apply tet_color D d hu hv (p.passage_b i).1 (p.passage_b i).2
      fin_cases j
      · exact ⟨0,((D i).b.vertices 0).symm.trans h⟩
      · exact ⟨1,((D i).b.vertices 1).symm.trans h⟩
      · exact ⟨3,((D i).b.vertices 3).symm.trans h⟩
    · exact (bandOutTB (D i).b.positive).agree (bandEndPA (D i).r.positive) q h

theorem agree (d : Domain K) {u v x}
    (hu : (patches D u).Node x) (hv : (patches D v).Node x) :
    (patches D u).tone x = (patches D v).tone x := by
  by_cases e : u = v
  · rw [e]
  by_cases h : Joined u v
  · rcases h with h|h
    · exact gate_colors D d h hu hv
    · exact (gate_colors D d h hv hu).symm
  exact shared_color D d
    (hu.on_face (intact D d u v e h) (both_blocks D d ⟨hu.member,hv.member⟩))

noncomputable def tint (x : X) : Bool := by
  classical
  exact if h : ∃ u, (patches D u).Node x then (patches D h.choose).tone x else false

theorem tint_at (d : Domain K) {x u} (m : (patches D u).Node x) :
    tint D x = (patches D u).tone x := by
  have h : ∃ u, (patches D u).Node x := ⟨u,m⟩
  simp only [tint,dif_pos h]
  exact agree D d h.choose_spec m

def mono (x y : X) := tint D x = tint D y

theorem chart_colors (d : Domain K) (u) :
    ColorChart (patches D u).n (patches D u).points (patches D u).c (mono D) := by
  intro i hi j hj
  have h (k) (hk : k < (patches D u).n) :
      tint D ((patches D u).points k) = ((patches D u).c k == 1) :=
    (tint_at D d (u := u) ⟨k,hk,rfl⟩).trans ((patches D u).tone_at k hk)
  rw [mono,h i hi,h j hj]

theorem residual_fill (d : Domain K) (w : TileRule.Weight) :
    ∃ L : HexFilling (region (patches D)) (Fin (F/2 * 28896)),
      ∀ t : Fin 3 → X, AffineIndependent ℝ t → Tri t ⊆ frontier (region (patches D)) →
        (∃ i j, range t ⊆ range ((patches D i).C.v j)) →
        ¬ mono D (t 0) (t 1) → mono D (t 1) (t 2) → TileRule.Mixed w L (t 0) (t 1) (t 2) :=
  residue D d (conforming D d) (chart_colors D d) w

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
