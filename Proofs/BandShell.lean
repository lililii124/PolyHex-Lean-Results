import InstalledBands
namespace PolyHex.Prescribed.Unnumbered.Installed
open Set Cubical MirrorBand
noncomputable section
variable {I : Type} {K R : Set X} {F q : ℕ} {Q : Grid K F q} {G : I → Band}
variable (h : Installed Q R G)

theorem sub (G : I → Band) (i) : (G i).body ⊆ support G := subset_iUnion (fun j => (G j).body) i

def mesh : HexFilling (support G) I where
  block i := (G i).G
  cover _ := mem_iUnion
  meet i j := by
    by_cases he : i = j
    · subst j
      rw [inter_self]
    exact (h.touch i j he).meet
  distinct := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := (G i).G.full
    exact disjoint_left.mp (h.touch i j ne).sep hx (eq.subset (interior_subset hx))

include h

theorem clear' : Disjoint (interior (support G)) R := by
  have inc : interior R ⊆ (support G)ᶜ := fun _ hx hy => disjoint_left.mp h.clear hy hx
  have t := h.regular.symm.subset.trans (closure_mono inc)
  rw [closure_compl] at t
  exact disjoint_left.mpr fun _ hx hy => t hy hx

theorem cap_clear (i b) : Disjoint (Assembly.relativeInterior ((G i).cap b)) R := by
  rcases h.ends i b with s|⟨j,ne,hj⟩
  · exact s
  have a : Assembly.relativeInterior ((G i).cap b) ⊆ interior (support G) :=
    FacetGeometry.shared_relative h.mesh.regular (i := i) (j := j)
      (g := (G i).G.face (if b then 5 else 4)) ((G i).cap_sub b) hj ne
  exact h.clear'.mono_left a

theorem on_side {x} (i) (m : x ∈ (G i).body) (r : x ∈ R) :
    ∃ b j t, x ∈ Tri ((G i).side b j t) := by
  have hx : x ∈ frontier (G i).body :=
    ⟨subset_closure m,fun hi => disjoint_left.mp h.clear' (interior_mono (sub G i) hi) r⟩
  obtain ⟨k,hk,hx⟩ := (G i).G.side_cover (G i).caps_disjoint hx
    (fun a => disjoint_left.mp (h.cap_clear i false) a r)
    (fun a => disjoint_left.mp (h.cap_clear i true) a r)
  obtain ⟨j,rfl⟩ := (by decide : ∀ k : Fin 6, k.val < 4 → ∃ j, MirrorBand.side j = k) k hk
  rw [(G i).fit.facet] at hx
  obtain ⟨b,t,hit⟩ := mem_iUnion₂.mp hx
  exact ⟨b,j,t,hit⟩

theorem skin {i b j t} (u : Tri ((G i).side b j t) ⊆ R) :
    Tri ((G i).side b j t) ⊆ frontier R := by
  have lt : Tri ((G i).side b j t) ⊆ ((G i).G.face (MirrorBand.side j)).body := by
    rw [(G i).fit.facet]
    exact (subset_iUnion (fun t => Tri ((G i).side b j t)) t).trans
      (subset_iUnion (fun b => ⋃ t, Tri ((G i).side b j t)) b)
  have left := lt.trans (((G i).G.face_sub _).trans (sub G i))
  exact fun _ hx => ⟨subset_closure (u hx),fun hy => disjoint_left.mp h.clear (left hx) hy⟩

variable {J : I → Type} (L : ∀ i, HexFilling (G i).body (J i))
    (caps : ∀ i b, (L i).HasFacet ((G i).cap b))
include caps

theorem consistent : HexFilling.Agree L := by
  intro i j ne x hi hj
  obtain ⟨a,b,m,u,v⟩ := h.touch i j ne x ⟨hi,hj⟩
  have cl : IsClosed ((G i).cap a ∩ (G j).cap b) :=
    (finite_range _).isCompact_convexHull.isClosed.inter
      (finite_range _).isCompact_convexHull.isClosed
  have cv := ((G i).facet a).1.2.2.1.inter ((G j).facet b).1.2.2.1
  refine ⟨_,m,(L i).face_of_face ((L i).face_of_facet (caps i a)) ⟨cl,cv,u⟩,?_⟩
  rw [inter_comm] at v
  exact (L j).face_of_face ((L j).face_of_facet (caps j b)) ⟨cl,cv,v⟩

def paving : HexFilling (support G) (Σ i, J i) :=
  HexFilling.join L (fun _ => mem_iUnion)
    (fun i _ hx j hy => by
      by_contra ne
      exact disjoint_left.mp (h.touch i j (Ne.symm ne)).sep hx hy)
    (h.consistent L caps)

theorem paving_facet {S} :
    (h.paving L caps).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  HexFilling.join_facet L _ _ _

end
end PolyHex.Prescribed.Unnumbered.Installed
