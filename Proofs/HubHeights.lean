import HubEdges
import FreeMaximum

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D U V : ↥C} {L : ↥C → X → ℝ}

structure HubForms (A D : ↥C) (L : ↥C → X → ℝ) : Prop where
  aff : ∀ U, Aff (L U)
  base : ∀ x, L A x = 0
  across : ∀ U, ∀ x ∈ A.val ∩ U.val, L U x = 0
  negative : ∀ U, U ≠ A → ∀ x ∈ A.val, x ∉ U.val → L U x < 0
  positive : ∀ U, U ≠ A → ∀ x ∈ U.val, x ∉ A.val → 0 < L U x
  common : ∀ U, ∀ x ∈ D.val ∩ U.val, L U x = L D x

theorem DoubleHub.forms (s : Surface K B) (m : Mesh K B C) (h : DoubleHub A D) :
    ∃ L, HubForms A D L := by
  obtain ⟨f,u,z,n,p⟩ := plane m (h.left D h.ne)
  have e (U : ↥C) : ∃ l, Aff l ∧ (U = A → ∀ x, l x = 0) ∧
      (∀ x ∈ A.val ∩ U.val, l x = 0) ∧
      (U ≠ A → ∀ x ∈ A.val, x ∉ U.val → l x < 0) ∧
      (U ≠ A → ∀ x ∈ U.val, x ∉ A.val → 0 < l x) ∧
      (∀ x ∈ D.val ∩ U.val, l x = f x) := by
    by_cases a : U = A
    · subst U
      refine ⟨fun _ => 0,⟨continuous_const,by intros; simp⟩,fun _ _ => rfl,fun _ _ => rfl,
        fun w => (w rfl).elim,fun w => (w rfl).elim,fun x hx => (z x ⟨hx.2,hx.1⟩).symm⟩
    by_cases d : U = D
    · subst U
      exact ⟨f,u,fun r => (a r).elim,z,fun _ => n,fun _ => p,fun _ _ => rfl⟩
    obtain ⟨l,v,b,c,r,t⟩ := match_right s m h u z p a d
    exact ⟨l,v,fun r => (a r).elim,b,fun _ => c,fun _ => r,t⟩
  choose L aff base across neg pos ag using e
  exact ⟨L,aff,base _ rfl,across,neg,pos,fun U x hx =>
    (ag U x hx).trans (ag D x ⟨hx.1,hx.1⟩).symm⟩

theorem HubForms.equal (s : Surface K B) (m : Mesh K B C) (h : DoubleHub A D)
    (r : HubForms A D L) (d : Neighbors U V) :
    ∀ x ∈ U.val ∩ V.val, L U x = L V x := by
  by_cases a : U = A
  · subst U
    exact fun x hx => (r.base _).trans (r.across V x hx).symm
  by_cases b : V = A
  · subst V
    exact fun x hx => (r.across U x ⟨hx.2,hx.1⟩).trans (r.base _).symm
  by_cases c : U = D
  · subst U
    exact fun x hx => (r.common V x hx).symm
  by_cases e : V = D
  · subst V
    exact fun x hx => r.common U x ⟨hx.2,hx.1⟩
  have ua := other m (h.left U (Ne.symm a))
  have va := other m (h.left V (Ne.symm b))
  have ud := other m (h.right U (Ne.symm c))
  have vd := other m (h.right V (Ne.symm e))
  refine two_edges s m d ua ud b e h.ne
    (four_touch s m d ua ud va vd (h.left _ h.ne))
    (four_touch s m d ud ua vd va (h.right _ h.ne.symm)) (r.aff U) (r.aff V) ?_
  rintro x hx (u|v)
  · exact (r.across U x ⟨u,hx.1⟩).trans (r.across V x ⟨u,hx.2⟩).symm
  exact (r.common U x ⟨v,hx.1⟩).trans (r.common V x ⟨v,hx.2⟩).symm

theorem HubForms.rise (s : Surface K B) (m : Mesh K B C) (h : DoubleHub A D)
    (r : HubForms A D L) : Rise L := by
  refine ⟨r.aff,fun _ _ d => r.equal s m h d,?_⟩
  intro U V d
  by_cases u : U = A
  · subst U
    intro x hx nx
    rw [r.base]
    exact r.positive _ (distinct d).symm x hx nx
  by_cases v : V = A
  · subst V
    intro x hx nx
    rw [r.base]
    exact r.negative _ u x hx nx
  obtain ⟨x,a,b⟩ := away s m (h.left V (Ne.symm v)) (h.left U (Ne.symm u)) (distinct d).symm
  have lt : L U x < L V x := by
    rw [r.across V x a]
    exact r.negative _ u x a.1 b
  exact strict_on_side m d (r.aff U) (r.aff V) (r.equal s m h d) a.2 lt

theorem DoubleHub.coherent (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (m : Mesh K B C) (h : DoubleHub A D) : ∃ f, Coherent K C f := by
  obtain ⟨_,r⟩ := h.forms s m
  exact (r.rise s m h).realize m cv d

end PolyHex.Prescribed.Unnumbered.Lift.Across
