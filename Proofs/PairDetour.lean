import SharedTriangle
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Plan
abbrev Kind := Option Fan.Slot

variable (p : Plan Q)

def piece (i : Fin (F/2)) : Kind → Set X
  | none => p.f.body (p.index i false)
  | some none => p.f.part (p.index i true) (p.mid i) none
  | some (some j) => p.f.part (p.index i true) (p.mid i) (some (p.ix i true j))

def smallTet (i : Fin (F/2)) (j : Fin 4) :=
  p.f.four (p.index i true) (p.mid i) (p.ix i true j)

theorem nondegenerate (i j) :
    AffineIndependent ℝ (p.smallTet i j) ∧ Tet (p.smallTet i j) = p.piece i (some (some j)) :=
  (p.f.split (p.index i true) (p.inner i)).2.2.2 _

include p in
theorem count : Fintype.card (Fin (F/2) × Kind) = 3 * F := by
  have n := Fintype.card_congr p.order.number
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at n
  simp only [Kind,Fan.Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  omega

theorem one (i) :
    (⋃ k : Kind, p.piece i k) =
      p.f.body (p.index i false) ∪ p.f.body (p.index i true) := by
  rw [← (p.f.split (p.index i true) (p.inner i)).1]
  ext x
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    rcases k with _|(_|j)
    · exact Or.inl hk
    · exact Or.inr (mem_iUnion.mpr ⟨none,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨some (p.ix i true j),hk⟩)
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨none,h⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact mem_iUnion.mpr ⟨some none,hk⟩
    | some j =>
      obtain ⟨a,rfl⟩ := slot_inverse (p.order.reading (i,true)) j
      exact mem_iUnion.mpr ⟨some (some a),hk⟩

theorem covers (d : Domain K) : (⋃ i, ⋃ k, p.piece i k) = K := by
  simp_rw [p.one]
  conv_rhs => rw [← (p.f.total d).1]
  ext x
  constructor
  · intro h
    obtain ⟨i,l|r⟩ := mem_iUnion.mp h
    · exact mem_iUnion.mpr ⟨_,l⟩
    · exact mem_iUnion.mpr ⟨_,r⟩
  · intro h
    obtain ⟨f,hf⟩ := mem_iUnion.mp h
    obtain ⟨⟨i,b⟩,rfl⟩ := p.order.number.surjective f
    cases b
    · exact mem_iUnion.mpr ⟨i,Or.inl hf⟩
    · exact mem_iUnion.mpr ⟨i,Or.inr hf⟩

theorem first (d : Domain K) (i) :
    p.piece i none ∩ p.piece i (some (some 0)) =
      peak p.f.z (segment ℝ (p.v i true 0) (p.v i true 1)) := by
  have sub : p.piece i (some (some 0)) ⊆ p.f.body (p.index i true) := by
    rw [← (p.f.split (p.index i true) (p.inner i)).1]
    exact subset_iUnion (p.f.part (p.index i true) (p.mid i)) (some (p.ix i true 0))
  have whole : p.f.side (p.index i true) (p.ix i true 0) ⊆ p.piece i (some (some 0)) :=
    peak_base _ _
  have common := p.shared d i
  have eq : p.piece i none ∩ p.piece i (some (some 0)) =
      p.f.side (p.index i true) (p.ix i true 0) :=
    Subset.antisymm (fun _ t => common.subset ⟨t.1,sub t.2⟩)
      (fun _ t => ⟨(common.symm.subset t).1,whole t⟩)
  rw [eq]
  exact congrArg (peak p.f.z) (p.edge_eq i true 0)

theorem second (d : Domain K) (i) :
    p.piece i (some (some 0)) ∩ p.piece i (some (some 3)) =
      peak (p.mid i) (segment ℝ p.f.z (p.v i true 0)) := by
  rw [piece,piece,(p.f.split (p.index i true) (p.inner i)).2.2.1,Fan.tile,Fan.tile,p.walls d]

theorem third (i) :
    p.piece i (some (some 3)) ∩ p.piece i (some none) =
      peak (p.mid i) (segment ℝ (p.v i true 3) (p.v i true 0)) := by
  rw [piece,piece,(p.f.split (p.index i true) (p.inner i)).2.2.1,Fan.tile,Fan.tile,Fan.as_side]
  rw [(p.f.local_peak _).side_trace (mem_singleton _)]
  exact congrArg (peak (p.mid i)) (p.edge_eq i true 3)

theorem entry_exit (d : Domain K) (i) :
    (p.piece i none ∩ p.piece i (some (some 0))) ∩
      (p.piece i (some (some 3)) ∩ p.piece i (some none)) = {p.v i true 0} := by
  let x := p.v i true 0
  let r := p.index i true
  let k := p.ix i true 0
  have entry : p.piece i none ∩ p.piece i (some (some 0)) = p.f.side r k :=
    (p.first d i).trans (congrArg (peak p.f.z) (p.edge_eq i true 0)).symm
  rw [entry,p.third]
  have part : p.piece i (some none) ∩ frontier (p.f.body r) = (Q.quad r).body :=
    (p.f.split (p.index i true) (p.inner i)).2.1 none
  have subset : peak (p.mid i) (segment ℝ (p.v i true 3) x) ⊆ p.piece i (some none) := by
    dsimp only [x]
    rw [← p.third]
    exact inter_subset_right
  have boundary : p.f.side r k ⊆ frontier (p.f.body r) := by
    rw [← p.f.skin]
    exact subset_iUnion (p.f.tile r) (some k)
  have base : (Q.quad r).body ⊆ frontier (p.f.body r) := by
    rw [← p.f.skin]
    exact subset_iUnion (p.f.tile r) none
  have endIn : peak (p.mid i) (segment ℝ (p.v i true 3) x) ⊆ p.piece i (some (some 3)) := by
    dsimp only [x]
    rw [← p.third]
    exact inter_subset_left
  have final := (p.f.split (p.index i true) (p.inner i)).2.1 (some (p.ix i true 3))
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · rintro z ⟨u,v⟩
    have b := part.subset ⟨subset v,boundary u⟩
    have l := (p.f.as_side r k).subset u
    have a := ((p.f.local_peak r).side_trace (mem_singleton r) k).subset ⟨l,b⟩
    have m := final.subset ⟨endIn v,base b⟩
    have w := (p.f.as_side r (p.ix i true 3)).subset m
    have c := ((p.f.local_peak r).side_trace (mem_singleton r) _).subset ⟨w,b⟩
    exact (p.first_last i true).subset ⟨a,c⟩
  · have a : x ∈ p.sideEdge i true 0 := by rw [p.edge_eq];exact left_mem_segment ℝ _ _
    exact ⟨peak_base _ _ a,peak_base _ _ (right_mem_segment ℝ _ _)⟩
end Plan
end PolyHex.Prescribed.Unnumbered.Pairing
