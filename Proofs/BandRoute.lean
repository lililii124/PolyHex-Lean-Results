import BandInterface
import GlobalPigment
import BandAllocation

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
noncomputable section
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)

/-- One end, and either a level of the turn or the adjoining straight passage. -/
abbrev BandId (F : ℕ) := Fin (F/2) × Bool × Option (Fin 4)

def arc (i : Fin (F/2)) (b : Bool) (j : Fin 4) : BandId F := (i,b,some j)
def link (i : Fin (F/2)) (b : Bool) : BandId F := (i,b,none)
def channel (i : Fin (F/2)) (b : Bool) : BatchId F := (i,if b then 2 else 1)

def home : BandId F → BatchId F
  | (i,b,some _) => owner i b
  | (i,b,none) => channel i b

def ramp (i : Fin (F/2)) (b : Bool) : Chart := if b then (D i).right else (D i).left
def path (i : Fin (F/2)) (b : Bool) : Chart := if b then (D i).last else (D i).first

theorem ramp_pos (i b) : PyrPos (ramp D i b) := by
  cases b
  · exact (D i).l.positive
  · exact (D i).r.positive

theorem path_pos (i b) : TetPos (path D i b) := by
  cases b
  · exact (D i).a.positive
  · exact (D i).b.positive

def line : BandId F → Band
  | (i,b,some j) => bend (ramp D i b) (ramp_pos D i b) j
  | (i,b,none) => straight (path D i b) (path_pos D i b)

theorem base_eq (i b) : (line D (arc i b 0)).cap false = (Q.quad (p.index i b)).body := by
  cases b
  · exact bend_base (D i).l
  · exact bend_base (D i).r

theorem line_base (f : Fin F) : ∃ a b, (line D a).cap b = (Q.quad f).body := by
  obtain ⟨⟨i,b⟩,rfl⟩ := p.order.number.surjective f
  exact ⟨_,_,base_eq D i b⟩

theorem actual (a : BandId F) : (patches D (home a)).FitsBand (line D a) := by
  rcases a with ⟨i,(_|_),(_|j)⟩
  · exact LocalScheme.Patch.fitsStraightA (D i).a.positive
  · exact LocalScheme.Patch.fitsBend (D i).l.positive j
  · exact LocalScheme.Patch.fitsStraightB (D i).b.positive
  · exact LocalScheme.Patch.fitsBend (D i).r.positive j

theorem ramp_eq (d : Domain K) (i b) :
    Projection.F (ramp D i b).toLinearMap '' Turns.roof = p.block (owner i b) := by
  cases b
  · exact (p.realizes i d (D i)).1
  · exact (p.realizes i d (D i)).2.2.2

theorem path_eq (d : Domain K) (i b) :
    Projection.F (path D i b).toLinearMap '' Tet TetPassage.v = p.block (channel i b) := by
  cases b
  · exact (p.realizes i d (D i)).2.1
  · exact (p.realizes i d (D i)).2.2.1

theorem arc_body (i b j) : (line D (arc i b j)).body =
    Projection.F (ramp D i b).toLinearMap '' Turns.band false j := rfl

theorem link_body (i b) : (line D (link i b)).body =
    Projection.F (path D i b).toLinearMap '' TetPassage.solid false :=
  straight_body (path_pos D i b)

theorem line_inside (d : Domain K) (a : BandId F) : (line D a).body ⊆ p.block (home a) := by
  rcases a with ⟨i,b,(_|j)⟩
  · exact (link_body D i b).subset.trans
      ((image_mono (TetPassage.subset false)).trans (path_eq D d i b).subset)
  · exact (arc_body D i b j).subset.trans
      ((image_mono (Turns.band_sub false j)).trans (ramp_eq D d i b).subset)

theorem line_refines (d : Domain K)
    (h : Installed Q (region (patches D)) (line D)) :
    ∃ M : Output Q, M.H = F/2 * 32216 := by
  obtain ⟨L,m⟩ := residual_fill D d (Installed.weight (line D))
  have sides : Installed.Carries (line D) L := by
    intro a b j t
    let v := (line D a).side b j t
    obtain ⟨col,face⟩ := actual D a
    obtain ⟨k,hk⟩ := face b j t
    have sub := (line D a).Y.side_range hk
    have fin : Tri v ⊆ region (patches D) :=
      hk.1.2.2.2.1.trans (((patches D (home a)).C.subset k).trans (subset_iUnion (fun l => (patches D l).R) (home a)))
    have spec (l) : tint D (v l) = (patches D (home a)).tone (v l) :=
      tint_at D d (LocalScheme.Patch.node_of_row (B := patches D (home a)) (k := k)
        (sub (mem_range_self l)))
    obtain ⟨s,c,e⟩ := col.mixed b j t
    apply m v ((line D a).Y.side_indep b j t)
      (h.skin (i := a) (b := b) (j := j) (t := t) fin) ⟨home a,k,sub⟩
    · rw [mono,spec,spec,s,c]
      decide
    · rw [mono,spec,spec,c,e]
  obtain ⟨M,num⟩ := h.close sides
  refine ⟨M,num.trans ?_⟩
  simp only [BandId,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin]
  omega

end
end PolyHex.Prescribed.Unnumbered.Pairing.Plan
