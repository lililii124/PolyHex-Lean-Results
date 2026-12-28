import MissingNeighbors

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

theorem misses_at (m : Mesh K B C) {U : ↥C} (l : Finset ↥C)
    (out : U ∉ l) (h : ∀ V ∈ l, ¬ Neighbors U V) :
    2 * l.card ≤ (nonContacts C).card := by
  classical
  let f : ↥l ⊕ ↥l → ↥(nonContacts C) := Sum.elim
    (fun V => ⟨(U,V.val),missing_pair.mpr
      ⟨fun e => out (e.symm ▸ V.property),h _ V.property⟩⟩)
    (fun V => ⟨(V.val,U),missing_pair.mpr
      ⟨fun e => out (e ▸ V.property),fun r => h _ V.property (other m r)⟩⟩)
  have inj : Function.Injective f := by
    rintro (V|V) (W|W) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : ↥(nonContacts C) => x.val.2) e))
    · have a : U = W.val := congrArg (fun x : ↥(nonContacts C) => x.val.1) e
      exact (out (a.symm ▸ W.property)).elim
    · have a : V.val = U := congrArg (fun x : ↥(nonContacts C) => x.val.1) e
      exact (out (a ▸ V.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : ↥(nonContacts C) => x.val.1) e))
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum,Fintype.card_coe] at size
  omega

theorem double_of_dense (m : Mesh K B C) (large : 5 ≤ C.card)
    (few : (nonContacts C).card + 2 ≤ C.card) : ∃ A D : ↥C, DoubleHub A D := by
  classical
  obtain ⟨A,D,ne,a,d⟩ := two_hubs few
  refine ⟨A,D,ne,a,d,?_⟩
  intro U ua ud
  let T : Finset ↥C := {A,D,U}
  let l := Finset.univ \ T
  have card : T.card = 3 := by
    simp [T,ne,ua.symm,ud.symm]
  have cnt : l.card = C.card - 3 := by
    rw [show l = Finset.univ \ T from rfl,
      Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_coe,card]
  have out : U ∉ l := by simp [l,T]
  by_contra n
  have many := misses_at m l out (by
    intro V h hit
    have b := (Finset.mem_sdiff.mp h).2
    simp only [T,Finset.mem_insert,Finset.mem_singleton,not_or] at b
    exact n ⟨V,b.1,b.2.1,hit⟩)
  omega

theorem six_hubs (s : Surface K B) (m : Mesh K B C)
    (b : B.card = 10) (n : C.card = 6) : ∃ A D : ↥C, DoubleHub A D := by
  have k := missing_bound s m
  rw [n,b] at k
  exact double_of_dense m (by omega) (by omega)

end PolyHex.Prescribed.Unnumbered.Lift.Across
