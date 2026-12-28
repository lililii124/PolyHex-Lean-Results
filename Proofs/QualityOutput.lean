import ReferenceWeights
import CompactQuality

namespace PolyHex.Prescribed
open Set Cubical Unnumbered.SJ
noncomputable section
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
  {S : Set Nodes} {z : Zoom}

def QualityOutput (S : Set Nodes) (z : Zoom) (M : Output Q) :=
  ∀ i, z.nodes (M.mesh.cell i).corner ∈ S

namespace HexFilling
variable {I J : Type} [Finite I] [Finite J]

theorem quality_complete (L : HexFilling K I) (within : Within S z L) (base : ∀ f, L.HasFacet (Q.quad f).body) :
    ∃ M : Output Q, M.H = Nat.card I ∧ QualityOutput S z M := by
  let e := (Finite.equivFin I).symm
  let T := L.reindex e
  let G : Geometric Q (Nat.card I) := {
    mesh := T.mesh
    regular := T.regular
    side := fun a => (T.block a.1).face a.2
    labels := ⟨fun i => (T.block i).distinct,fun i => (T.block i).listed⟩
    caps := by
      intro f
      obtain ⟨i,hi⟩ := (L.reindex_facet e _).mpr (base f)
      exact ⟨i,hi.1.2.2.2⟩ }
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  exact ⟨G.withTable t,rfl,fun i => within (e i)⟩

theorem quality_union {A B : Set X} (L : HexFilling A I) (R : HexFilling B J)
    (a : Within S z L) (b : Within S z R)
    (cov : K = A ∪ B) (sep : Disjoint (interior A) B) (rev : Disjoint A (interior B))
    (base : ∀ f, L.HasFacet (Q.quad f).body) (common : LocalSplit.Common L R (A ∩ B)) :
    ∃ M : Output Q, M.H = Nat.card I + Nat.card J ∧ QualityOutput S z M := by
  let P : Bool → Set X := fun b => cond b B A
  let D : Bool → Type := fun b => cond b J I
  let U : ∀ b, HexFilling (P b) (D b) := by
    intro b
    cases b
    · exact L
    · exact R
  have cover (x) : x ∈ K ↔ ∃ i, x ∈ P i := by
    rw [cov]
    constructor
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨(_|_),h⟩
      · exact Or.inl h
      · exact Or.inr h
  have priv (i) (x) (hx : x ∈ interior (P i)) (j) (hy : x ∈ P j) : j = i := by
    cases i <;> cases j
    · rfl
    · exact (disjoint_left.mp sep hx hy).elim
    · exact (disjoint_left.mp rev hy hx).elim
    · rfl
  have agree : Agree U := by
    intro i j ne x hi hj
    cases i <;> cases j
    · exact (ne rfl).elim
    · obtain ⟨E,h,a,b⟩ := common x ⟨hi,hj⟩
      exact ⟨E,h,L.face_of_facet a,R.face_of_facet b⟩
    · obtain ⟨E,h,a,b⟩ := common x ⟨hj,hi⟩
      exact ⟨E,h,R.face_of_facet b,L.face_of_facet a⟩
    · exact (ne rfl).elim
  letI : ∀ b, Finite (D b) := by
    intro b
    cases b
    · exact ‹Finite I›
    · exact ‹Finite J›
  have card : Nat.card (Σ b, D b) = Nat.card I + Nat.card J := by
    have eq : Nat.card (Σ b, D b) = ∑ b, Nat.card (D b) := by
      letI : ∀ b, Fintype (D b) := fun b => Fintype.ofFinite _
      simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
    rw [eq,Fintype.sum_bool]
    exact add_comm _ _
  let T := join U cover priv agree
  have keep (f) : T.HasFacet (Q.quad f).body :=
    (join_facet U cover priv agree).mpr ⟨false,base f⟩
  have ht : Within S z T := by
    rintro ⟨(_|_),i⟩
    · exact a i
    · exact b i
  obtain ⟨M,h,r⟩ := T.quality_complete ht keep
  exact ⟨M,h.trans card,r⟩
end HexFilling

namespace Unnumbered.Installed
variable {R : Set X} {I : Type} {G : I → Band} (h : Installed Q R G)
include h

theorem close_quality [Finite I] {n : ℕ} {B : HexFilling R (Fin n)} (b : Presented G B)
    (band : ∀ i, Within S z (Station.fixed (G i))) (body : Within S z B) :
    ∃ M : Output Q, M.H = Nat.card I * 332 + n ∧ QualityOutput S z M := by
  obtain ⟨A,skin,a,lim⟩ := h.reference_full band
  obtain ⟨M,count,good⟩ := A.quality_union B lim body h.cover h.clear' h.clear skin (h.match_reference a b)
  let e : (Σ _ : I, Fin 332) ≃ I × Fin 332 :=
    ⟨fun a => (a.1,a.2),fun a => ⟨a.1,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨M,count.trans ?_,good⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin n),
    Nat.card_eq_fintype_card (α := Fin 332),Fintype.card_fin,Fintype.card_fin]

end Unnumbered.Installed
end
end PolyHex.Prescribed
