import BandShell

namespace PolyHex.Prescribed.Unnumbered.Installed
open Set Cubical MirrorBand
noncomputable section
variable {I : Type} {K R : Set X} {F q : ℕ} {Q : Grid K F q} (G : I → Band)

def owns (E : Set X) (i : I) := E ⊆ (G i).body ∧ ∃ k, (G i).Y.m k ∈ E

open scoped Classical in
def weight : TileRule.Weight := fun E x =>
  if a : ∃ i, owns G E i then (G a.choose).Y.alloc x else ⟨1,one_pos⟩

def Carries {J : Type} {S} (L : HexFilling S J) :=
  ∀ i b j t, let v := (G i).side b j t
    TileRule.Mixed (weight G) L (v 0) (v 1) (v 2)

theorem owner_side (i : I) (d j t) :
    owns G {(G i).side d j t 1,(G i).side d j t 2} i := by
  have sub (k) : (G i).side d j t k ∈ (G i).body :=
    (G i).fit.body.subset ((G i).Y.side_mem d j t k)
  refine ⟨insert_subset_iff.mpr ⟨sub 1,singleton_subset_iff.mpr (sub 2)⟩,
    (TileCert.edgeColumns j).2,?_⟩
  cases t
  · exact mem_insert_of_mem _ (mem_singleton _)
  · exact mem_insert _ _

variable {G} (h : Installed Q R G)
include h

theorem owner_unique {E} {i j} (a : owns G E i) (b : owns G E j) : i = j := by
  obtain ⟨k,hk⟩ := a.2
  by_contra ne
  exact (h.touch i j ne).off k (b.1 hk)

theorem weighted {E i} (m : owns G E i) (x) : weight G E x = (G i).Y.alloc x := by
  have a : ∃ j, owns G E j := ⟨i,m⟩
  rw [weight,dif_pos a,h.owner_unique a.choose_spec m]

theorem lateral_rule {J : Type} {S} {L : HexFilling S J}
    (i : I) (b j t) (c : WeightedTriangle.Carried L ((G i).side b j t)
      (fun k => ((G i).Y.alloc ((G i).side b j t k)).val)) :
    TileRule.Mixed (weight G) L ((G i).side b j t 0) ((G i).side b j t 1)
      ((G i).side b j t 2) := by
  unfold TileRule.Mixed
  simp only [h.weighted (owner_side G i b j t)]
  let v := (G i).side b j t
  have a : ![v 0,v 1,v 2] = v := by funext k;fin_cases k <;> rfl
  have w : ![((G i).Y.alloc (v 0)).val,((G i).Y.alloc (v 1)).val,((G i).Y.alloc (v 2)).val] =
      fun k => ((G i).Y.alloc (v k)).val := by funext k;fin_cases k <;> rfl
  rw [a,w]
  exact c

theorem full : ∃ L : HexFilling (support G) (Σ _ : I, Fin 332),
    (∀ f, L.HasFacet (Q.quad f).body) ∧ Carries G L := by
  choose P a t _ using fun i => (G i).fit.filling
  have endFaces (i b) : (P i).HasFacet ((G i).cap b) := by
    cases b
    · exact (a i).1
    · exact (a i).2
  refine ⟨h.paving P endFaces,?_,?_⟩
  · intro f
    obtain ⟨i,b,m⟩ := h.base f
    exact (h.paving_facet P endFaces).mpr ⟨i,m ▸ endFaces i b⟩
  · intro i b j k
    exact h.lateral_rule i b j k (LocalSplit.carried_mono (t i b j k)
      (fun _ m => (h.paving_facet P endFaces).mpr ⟨i,m⟩))

theorem match_surfaces {J L : Type} {A : HexFilling (support G) J} {B : HexFilling R L}
    (a : Carries G A) (b : Carries G B) : LocalSplit.Common A B (support G ∩ R) := by
  rintro x ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨d,j,t,hit⟩ := h.on_side i hi hy
  let v := (G i).side d j t
  have eq : ![v 0,v 1,v 2] = v := by funext k;fin_cases k <;> rfl
  exact (a i d j t).common (b i d j t) x
    (by change x ∈ Tri ![v 0,v 1,v 2];rw [eq];exact hit)

theorem close [Finite I] {n : ℕ} {B : HexFilling R (Fin n)} (b : Carries G B) :
    ∃ M : Output Q, M.H = Nat.card I * 332 + n := by
  obtain ⟨A,skin,a⟩ := h.full
  obtain ⟨M,count,_⟩ := A.complete_union B h.cover h.clear' h.clear skin (h.match_surfaces a b)
  let e : (Σ _ : I, Fin 332) ≃ I × Fin 332 :=
    ⟨fun a => (a.1,a.2),fun a => ⟨a.1,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨M,count.trans ?_⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card (α := Fin n),
    Nat.card_eq_fintype_card (α := Fin 332),Fintype.card_fin,Fintype.card_fin]

end
end PolyHex.Prescribed.Unnumbered.Installed
