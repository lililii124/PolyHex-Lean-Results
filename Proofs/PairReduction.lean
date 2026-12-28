import OddBlocks
import HallFinite
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Finset

variable {α : Type} [DecidableEq α] {G : α → α → Prop}
  {V S A : Finset α} {P : Finset (Finset α)}

theorem Blocks.representatives (h : Blocks G V S P) (good : Criterion G V) :
    ∃ f : ↥P → α, Function.Injective f ∧
      ∀ i, f i ∈ S ∧ ∃ x ∈ i.val, G x (f i) := by
  classical
  let t : ↥P → Finset α := fun i => S.filter fun y => ∃ x ∈ i.val, G x y
  have hall (U : Finset ↥P) : U.card ≤ (U.biUnion t).card := by
    let R := U.image Subtype.val
    have incl : R ⊆ P := by
      intro A a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact i.property
    have boundary : U.biUnion t ⊆ S := by
      intro y hy
      obtain ⟨i,_,k⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp k).1
    have b : Blocks G V (U.biUnion t) R := by
      refine ⟨Subset.trans boundary h.sub,?_,fun A a => h.odd A (incl a),
        fun A a B b => h.apart A (incl a) B (incl b),?_⟩
      · intro A a y hy
        obtain ⟨yv,ns⟩ := mem_sdiff.mp (h.inside A (incl a) hy)
        exact mem_sdiff.mpr ⟨yv,fun k => ns (boundary k)⟩
      · intro A a x hx y hy e
        obtain ⟨i,u,rfl⟩ := mem_image.mp a
        exact (h.closed _ i.property x hx y hy e).imp_right fun k =>
          mem_biUnion.mpr ⟨i,u,mem_filter.mpr ⟨k,x,hx,e⟩⟩
    have count := good _ _ b
    rwa [show R.card = U.card from card_image_of_injective _ Subtype.val_injective] at count
  obtain ⟨f,i,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,i,fun a => mem_filter.mp (m a)⟩

/-- A cut in one odd block after removing its chosen endpoint lifts to a
larger cut of the full graph. Maximality saves two in the estimate. -/
theorem Blocks.reduce (h : Blocks G V S P) (e : P.card = S.card) (l : Largest G V S)
    (sy : Symmetric G) (even : V.card % 2 = 0) (good : Criterion G V)
    (a : A ∈ P) {x : α} (hx : x ∈ A) : Criterion G (A.erase x) := by
  intro Y Q c
  let T := insert x Y
  have xt : x ∉ Y := fun k => (mem_erase.mp (c.sub k)).1 rfl
  have small : T ⊆ A := insert_subset hx (Subset.trans c.sub (erase_subset _ _))
  have disj : Disjoint S T := disjoint_left.mpr fun i iS it =>
    (mem_sdiff.mp (h.inside A a (small it))).2 iS
  have asep (D) (d : D ∈ P.erase A) : Disjoint D A :=
    h.apart _ (mem_erase.mp d).2 _ a (mem_erase.mp d).1
  have subQ (B) (b : B ∈ Q) : B ⊆ A := fun _ z =>
    (mem_erase.mp (mem_sdiff.mp (c.inside _ b z)).1).2
  have cross (D) (d : D ∈ P.erase A) (B) (b : B ∈ Q) : Disjoint D B :=
    disjoint_left.mpr fun _ u v => disjoint_left.mp (asep D d) u (subQ B b v)
  have pq : Disjoint (P.erase A) Q := by
    refine disjoint_left.mpr fun B d b => ?_
    have empty := (disjoint_self_iff_empty B).mp (cross B d B b)
    have odd := c.odd _ b
    simp [empty] at odd
  have b : Blocks G V (S ∪ T) (P.erase A ∪ Q) := by
    refine ⟨union_subset h.sub (fun _ it => (mem_sdiff.mp (h.inside _ a (small it))).1),
      ?_,?_,?_,?_⟩
    · intro D d i u
      rcases mem_union.mp d with k|k
      · obtain ⟨iv,ns⟩ := mem_sdiff.mp (h.inside _ (mem_erase.mp k).2 u)
        exact mem_sdiff.mpr ⟨iv,fun j => disjoint_left.mp (asep D k) u
          (small ((mem_union.mp j).resolve_left ns))⟩
      · obtain ⟨iv,ns⟩ := mem_sdiff.mp (h.inside _ a (subQ D k u))
        obtain ⟨ix,ny⟩ := mem_sdiff.mp (c.inside D k u)
        exact mem_sdiff.mpr ⟨iv,fun j => ny ((mem_insert.mp
          ((mem_union.mp j).resolve_left ns)).resolve_left (mem_erase.mp ix).1)⟩
    · intro D d
      rcases mem_union.mp d with k|k
      · exact h.odd _ (mem_erase.mp k).2
      · exact c.odd _ k
    · intro D d B b ne
      rcases mem_union.mp d with i|i <;> rcases mem_union.mp b with j|j
      · exact h.apart _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 ne
      · exact cross D i B j
      · exact (cross B j D i).symm
      · exact c.apart D i B j ne
    · intro D d z hz y hy edge
      rcases mem_union.mp d with k|k
      · exact (h.closed D (mem_erase.mp k).2 z hz y hy edge).imp_right (mem_union_left _)
      · rcases h.closed A a z (subQ D k hz) y hy edge with m|m
        · by_cases eq : y = x
          · exact Or.inr (mem_union_right _ (mem_insert.mpr (Or.inl eq)))
          exact (c.closed D k z hz y (mem_erase.mpr ⟨eq,m⟩) edge).imp_right
            fun z => mem_union_right _ (mem_insert_of_mem z)
        · exact Or.inr (mem_union_left _ m)
  have size : (S ∪ T).card = S.card + (Y.card+1) := by
    rw [card_union_of_disjoint disj,show T.card = _ from card_insert_of_not_mem xt]
  have gap := l.gap sy even good b (by omega)
  rw [card_union_of_disjoint pq,card_erase_of_mem a,size] at gap
  have pos := card_pos.mpr (show P.Nonempty from ⟨A,a⟩)
  omega

end PolyHex.Prescribed.Unnumbered.Pairing
