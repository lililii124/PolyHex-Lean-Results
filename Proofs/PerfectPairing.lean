import PairReduction
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Finset
variable {α ι : Type} [DecidableEq α] {G : α → α → Prop}
  {V S A : Finset α} {P : Finset (Finset α)}

theorem Paired.union {W : Finset α} (d : Disjoint V W) (p : Paired G V)
    (q : Paired G W) : Paired G (V ∪ W) := by
  obtain ⟨f,u⟩ := p
  obtain ⟨g,v⟩ := q
  refine ⟨fun x => if x ∈ V then f x else g x,?_⟩
  intro x hx
  rcases mem_union.mp hx with i|j
  · obtain ⟨m,h,n,e⟩ := u x i
    simp only [if_pos i,if_pos m]
    exact ⟨mem_union_left _ m,h,n,e⟩
  · obtain ⟨m,h,n,e⟩ := v x j
    have miss (z) (hz : z ∈ W) : z ∉ V := fun k => disjoint_left.mp d k hz
    simp only [if_neg (miss x j),if_neg (miss _ m)]
    exact ⟨mem_union_right _ m,h,n,e⟩

theorem Paired.combine {W : ι → Finset α} (d : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (p : ∀ i, Paired G (W i)) (I : Finset ι) : Paired G (I.biUnion W) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨id,by simp⟩
  | @insert i I hi ih =>
    rw [biUnion_insert]
    refine Paired.union (disjoint_left.mpr ?_) (p i) ih
    intro x hx h
    obtain ⟨j,hj,k⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (d i j (fun eq => hi (eq.symm ▸ hj))) hx k

theorem Paired.add {x y : α} (sy : Symmetric G) (edge : G x y) (hx : x ∈ A)
    (hy : y ∉ A) (p : Paired G (A.erase x)) : Paired G (insert y A) := by
  have ne : x ≠ y := fun e => hy (e ▸ hx)
  have one : Paired G {y,x} := by
    refine ⟨fun z => if z = x then y else x,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|k
    · simp [ne,ne.symm,sy edge]
    · obtain rfl := mem_singleton.mp k
      simp [ne,ne.symm,edge]
  have d : Disjoint {y,x} (A.erase x) := by
    refine disjoint_left.mpr ?_
    intro z hz k
    rcases mem_insert.mp hz with rfl|u
    · exact hy (mem_erase.mp k).2
    · exact (mem_erase.mp k).1 (mem_singleton.mp u)
  have e : ({y,x} : Finset α) ∪ A.erase x = insert y A := by
    ext u
    simp only [mem_union,mem_insert,mem_singleton,mem_erase]
    by_cases eq : u = x
    · subst u
      simp [hx]
    · simp [eq]
  rw [← e]
  exact one.union d p

theorem glue (h : Blocks G V S P) (e : P.card = S.card)
    (cov : V \ S = P.biUnion id) (good : Criterion G V)
    (sy : Symmetric G) (smaller : ∀ A ∈ P, ∀ x ∈ A, Paired G (A.erase x)) : Paired G V := by
  obtain ⟨f,inj,m⟩ := h.representatives good
  let W : ↥P → Finset α := fun i => insert (f i) i.val
  have out (i j : ↥P) : f i ∉ j.val :=
    fun k => (mem_sdiff.mp (h.inside _ j.property k)).2 (m i).1
  have d (i j) (ne : i ≠ j) : Disjoint (W i) (W j) := by
    refine disjoint_left.mpr ?_
    intro z u v
    rcases mem_insert.mp u with eq|a <;> rcases mem_insert.mp v with eq'|b
    · exact ne (inj (eq.symm.trans eq'))
    · exact out i j (eq ▸ b)
    · exact out j i (eq' ▸ a)
    · exact disjoint_left.mp (h.apart _ i.property _ j.property (fun k => ne (Subtype.ext k))) a b
  have all (i) : Paired G (W i) := by
    obtain ⟨x,hx,u⟩ := (m i).2
    exact Paired.add sy u hx (out i i) (smaller _ i.property x hx)
  have rep : univ.image f = S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (m i).1
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,e]
  have same : univ.biUnion W = V := by
    ext z
    constructor
    · intro k
      obtain ⟨i,_,w⟩ := mem_biUnion.mp k
      rcases mem_insert.mp w with rfl|u
      · exact h.sub (m i).1
      · exact (mem_sdiff.mp (h.inside _ i.property u)).1
    · intro hz
      by_cases s : z ∈ S
      · rw [← rep] at s
        obtain ⟨i,k,rfl⟩ := mem_image.mp s
        exact mem_biUnion.mpr ⟨i,k,mem_insert_self _ _⟩
      · have zP := mem_sdiff.mpr ⟨hz,s⟩
        rw [cov] at zP
        obtain ⟨A,a,u⟩ := mem_biUnion.mp zP
        exact mem_biUnion.mpr ⟨⟨A,a⟩,mem_univ _,mem_insert_of_mem u⟩
  exact same ▸ Paired.combine d all univ

/-- Sufficiency of the odd-block criterion for finite undirected graphs. -/
theorem of_criterion (sy : Symmetric G) (ev : V.card % 2 = 0)
    (good : Criterion G V) : Paired G V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    obtain ⟨S,P,h,e,l⟩ := maximal G V
    apply glue h e (l.cover sy ev good h e) good sy
    intro A a x hx
    have sub : A ⊆ V := Subset.trans (h.inside _ a) sdiff_subset
    have proper : A.erase x ⊂ V := ⟨Subset.trans (erase_subset _ _) sub,
      fun k => (mem_erase.mp (k (sub hx))).1 rfl⟩
    apply ih _ proper _ (h.reduce e l sy ev good a hx)
    have o := h.odd A a
    rw [card_erase_of_mem hx]
    omega

end PolyHex.Prescribed.Unnumbered.Pairing
