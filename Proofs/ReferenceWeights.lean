import StationaryBand
import ExchangeShapes

namespace PolyHex.Prescribed.Unnumbered.Installed
open Set Cubical MirrorBand SJ
noncomputable section
variable {I : Type} {K R : Set X} {F q : ℕ} {Q : Grid K F q} (G : I → Band)

open scoped Classical in
def referenceWeight : TileRule.Weight := fun E x =>
  if a : ∃ i, owns G E i then Station.weight (G a.choose) x else ⟨1,one_pos⟩

def Presented {J : Type} {S} (L : HexFilling S J) :=
  ∀ i b j t, let v := (G i).side b j t
    TileRule.Mixed (referenceWeight G) L (v 0) (v 1) (v 2)

theorem reference_capped {W : Set ℝ} (one : (1:ℝ) ∈ W)
    (cap : ∀ i x, (Station.weight (G i) x).val ∈ W) : Capped W (referenceWeight G) := by
  intro E x
  unfold referenceWeight
  split
  · exact cap _ _
  · exact one

variable {G} (h : Installed Q R G)
include h
theorem ref_weighted {E i} (m : owns G E i) (x) : referenceWeight G E x = Station.weight (G i) x := by
  have a : ∃ j, owns G E j := ⟨i,m⟩
  rw [referenceWeight,dif_pos a,h.owner_unique a.choose_spec m]

theorem reference_rule {J : Type} {S} {L : HexFilling S J}
    (i : I) (b j t) (c : WeightedTriangle.Carried L ((G i).side b j t)
      (fun k => (Station.weight (G i) ((G i).side b j t k)).val)) :
    TileRule.Mixed (referenceWeight G) L ((G i).side b j t 0) ((G i).side b j t 1)
      ((G i).side b j t 2) := by
  unfold TileRule.Mixed
  simp only [h.ref_weighted (owner_side G i b j t)]
  let v := (G i).side b j t
  have a : ![v 0,v 1,v 2] = v := by funext k;fin_cases k <;> rfl
  have w : ![(Station.weight (G i) (v 0)).val,(Station.weight (G i) (v 1)).val,(Station.weight (G i) (v 2)).val] =
      fun k => (Station.weight (G i) (v k)).val := by funext k;fin_cases k <;> rfl
  rw [a,w]
  exact c


theorem reference_full {S : Set Nodes} {z : Zoom}
    (bound : ∀ i, Within S z (Station.fixed (G i))) :
    ∃ L : HexFilling (support G) (Σ _ : I, Fin 332),
      (∀ f, L.HasFacet (Q.quad f).body) ∧ Presented G L ∧ Within S z L := by
  let P (i) := Station.fixed (G i)
  have caps (i b) : (P i).HasFacet ((G i).cap b) := Station.fixed_cap _ _
  refine ⟨h.paving P caps,?_,?_,fun a => bound a.1 a.2⟩
  · intro f
    obtain ⟨i,b,m⟩ := h.base f
    exact (h.paving_facet P caps).mpr ⟨i,m ▸ caps i b⟩
  · intro i b j k
    exact h.reference_rule i b j k (LocalSplit.carried_mono (Station.fixed_side (G i) b j k)
      (fun _ m => (h.paving_facet P caps).mpr ⟨i,m⟩))

theorem match_reference {J L : Type} {A : HexFilling (support G) J} {B : HexFilling R L}
    (a : Presented G A) (b : Presented G B) : LocalSplit.Common A B (support G ∩ R) := by
  rintro x ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨d,j,t,hit⟩ := h.on_side i hi hy
  let v := (G i).side d j t
  have eq : ![v 0,v 1,v 2] = v := by funext k;fin_cases k <;> rfl
  exact (a i d j t).common (b i d j t) x
    (by change x ∈ Tri ![v 0,v 1,v 2];rw [eq];exact hit)


end
end PolyHex.Prescribed.Unnumbered.Installed
