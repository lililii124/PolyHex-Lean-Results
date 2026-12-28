import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset

/- A separator formulation of the perfect matching criterion.
   The odd blocks need not be maximal or connected. -/
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Finset

variable {α : Type} [DecidableEq α] {G : α → α → Prop}
  {V S A : Finset α} {P : Finset (Finset α)}

def Paired (G : α → α → Prop) (V : Finset α) : Prop :=
  ∃ f : α → α, ∀ x ∈ V, f x ∈ V ∧ f (f x) = x ∧ x ≠ f x ∧ G x (f x)

structure Blocks (G : α → α → Prop) (V S : Finset α) (P : Finset (Finset α)) : Prop where
  sub : S ⊆ V
  inside : ∀ A ∈ P, A ⊆ V \ S
  odd : ∀ A ∈ P, A.card % 2 = 1
  apart : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  closed : ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ V, G x y → y ∈ A ∨ y ∈ S

def Criterion (G : α → α → Prop) (V : Finset α) : Prop :=
  ∀ S P, Blocks G V S P → P.card ≤ S.card

def rest (V S : Finset α) (P : Finset (Finset α)) : Finset α :=
  (V \ S) \ P.biUnion id

def Largest (G : α → α → Prop) (V S : Finset α) : Prop :=
  ∀ T Q, Blocks G V T Q → Q.card = T.card → T.card ≤ S.card

theorem maximal (G : α → α → Prop) (V : Finset α) :
    ∃ S P, Blocks G V S P ∧ P.card = S.card ∧ Largest G V S := by
  classical
  let F := V.powerset.filter (fun T => ∃ Q, Blocks G V T Q ∧ Q.card = T.card)
  have ne : F.Nonempty := by
    have b : Blocks G V ∅ ∅ :=
      ⟨empty_subset _,by simp,by simp,by simp,by simp⟩
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),∅,b,rfl⟩⟩
  obtain ⟨S,s,h⟩ := exists_max_image F card ne
  obtain ⟨P,b,e⟩ := (mem_filter.mp s).2
  exact ⟨S,P,b,e,fun T Q c w => h T (mem_filter.mpr ⟨mem_powerset.mpr c.sub,Q,c,w⟩)⟩

theorem Blocks.cover_sub (h : Blocks G V S P) : P.biUnion id ⊆ V \ S := by
  intro x hx
  obtain ⟨A,a,z⟩ := mem_biUnion.mp hx
  exact h.inside A a z

theorem Blocks.parity (h : Blocks G V S P) (even : V.card % 2 = 0) :
    (rest V S P).card % 2 = (S.card + P.card) % 2 := by
  have sum : ∀ U : Finset (Finset α), U ⊆ P → (∑ A ∈ U, A.card) % 2 = U.card % 2 := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      intro sub
      have o := h.odd a (sub (mem_insert_self a _))
      have k := ih (fun _ hx => sub (mem_insert_of_mem hx))
      rw [sum_insert ha,card_insert_of_not_mem ha]
      omega
  have count : (P.biUnion id).card = ∑ A ∈ P, A.card := card_biUnion h.apart
  have big := card_le_card h.cover_sub
  have le := card_le_card h.sub
  rw [rest,card_sdiff h.cover_sub,card_sdiff h.sub,count]
  rw [card_sdiff h.sub,count] at big
  have p := sum P (fun _ ha => ha)
  omega

theorem Blocks.grow (h : Blocks G V S P) {x : α} (hx : x ∈ rest V S P) :
    Blocks G V (insert x S) P := by
  obtain ⟨s,m⟩ := mem_sdiff.mp hx
  refine ⟨insert_subset (mem_sdiff.mp s).1 h.sub,?_,h.odd,h.apart,?_⟩
  · intro A a y hy
    obtain ⟨u,v⟩ := mem_sdiff.mp (h.inside A a hy)
    refine mem_sdiff.mpr ⟨u,fun w => ?_⟩
    rcases mem_insert.mp w with rfl|k
    · exact m (mem_biUnion.mpr ⟨A,a,hy⟩)
    · exact v k
  · intro A a y hy z hz e
    exact (h.closed A a y hy z hz e).imp_right mem_insert_of_mem

theorem Blocks.append_rest (h : Blocks G V S P) (sy : Symmetric G)
    (o : (rest V S P).card % 2 = 1) :
    ∃ Q, Blocks G V S Q ∧ Q.card = P.card + 1 := by
  let R := rest V S P
  have sep (A) (a : A ∈ P) : Disjoint R A := by
    refine disjoint_left.mpr fun x hx ax => ?_
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨A,a,ax⟩)
  have fresh : R ∉ P := by
    intro a
    have z := (disjoint_self_iff_empty R).mp (sep R a)
    change R.card % 2 = 1 at o
    simp [z] at o
  refine ⟨insert R P,⟨h.sub,?_,?_,?_,?_⟩,card_insert_of_not_mem fresh⟩
  · intro A a
    rcases mem_insert.mp a with rfl|m
    · exact sdiff_subset
    · exact h.inside A m
  · intro A a
    rcases mem_insert.mp a with rfl|m
    · exact o
    · exact h.odd A m
  · intro A a B b ne
    rcases mem_insert.mp a with rfl|i <;> rcases mem_insert.mp b with rfl|j
    · exact (ne rfl).elim
    · exact sep B j
    · exact (sep A i).symm
    · exact h.apart A i B j ne
  · intro A a x hx y hy e
    rcases mem_insert.mp a with rfl|m
    · by_cases ys : y ∈ S
      · exact Or.inr ys
      refine Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,ys⟩,fun k => ?_⟩)
      obtain ⟨B,b,yb⟩ := mem_biUnion.mp k
      obtain ⟨xs,out⟩ := mem_sdiff.mp hx
      obtain ⟨xv,ns⟩ := mem_sdiff.mp xs
      exact out (mem_biUnion.mpr ⟨B,b,(h.closed B b y yb x xv (sy e)).resolve_right ns⟩)
    · exact h.closed A m x hx y hy e

theorem Largest.gap (l : Largest G V S) (sy : Symmetric G) (ev : V.card % 2 = 0)
    (good : Criterion G V) {T Q} (p : Blocks G V T Q) (more : S.card < T.card) :
    Q.card + 2 ≤ T.card := by
  have le := good T Q p
  have ne : Q.card ≠ T.card := fun e => more.not_le (l T Q p e)
  have lt : Q.card < T.card := lt_of_le_of_ne le ne
  by_contra bad
  have par := p.parity ev
  obtain ⟨U,u,n⟩ := p.append_rest sy (by omega)
  exact more.not_le (l T U u (by omega))

theorem Largest.cover (l : Largest G V S) (sy : Symmetric G) (ev : V.card % 2 = 0)
    (good : Criterion G V) (h : Blocks G V S P) (e : P.card = S.card) :
    V \ S = P.biUnion id := by
  refine Subset.antisymm ?_ h.cover_sub
  intro x hx
  by_contra miss
  have p := h.grow (mem_sdiff.mpr ⟨hx,miss⟩ : x ∈ rest V S P)
  have n := card_insert_of_not_mem (mem_sdiff.mp hx).2
  have a := l.gap sy ev good p (by omega)
  omega

end PolyHex.Prescribed.Unnumbered.Pairing
