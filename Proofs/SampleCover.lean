import PatchCriterion
import CutGrid
import HullVertices

namespace PolyHex.Prescribed.Unnumbered.Sampling
open Set Cubical BoundaryQuads PlaneCut
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (P : CutGrid.Planes Q diag)

abbrev Chamber := {s // Active K P.form P.offset s}
abbrev Index := Chamber P ⊕ Fin F

def patch : Index P → Set X
  | .inl s => P.Region s.val
  | .inr i => (Q.quad i).body

theorem cell_face (s : Chamber P) (i : Fin F) :
    IsExtreme ℝ (P.Region s.val) (P.Region s.val ∩ (Q.quad i).body) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz line
  have m := hz.2
  rw [← halfQuad_union (Q.quad i) (diag i)] at m
  have use (b : Bool) (mem : z ∈ halfQuad (Q.quad i) (diag i) b) :
      x ∈ (Q.quad i).body ∧ y ∈ (Q.quad i).body := by
    have h := (P.trace s.val (i,b)).2 hx hy ⟨hz.1,mem⟩ line
    exact ⟨halfQuad_subset _ _ b h.1.2,halfQuad_subset _ _ b h.2.2⟩
  have both := m.elim (use false) (use true)
  exact ⟨⟨hx,both.1⟩,hy,both.2⟩

theorem covering (d : Domain K) (x : X) : x ∈ K ↔ ∃ i, x ∈ patch P i := by
  constructor
  · intro hx
    obtain ⟨s,m⟩ := mem_iUnion.mp ((P.decomposition d).cover.symm.subset hx)
    exact ⟨.inl s,m⟩
  · rintro ⟨s|i,m⟩
    · exact (P.decomposition d).cover.subset (mem_iUnion.mpr ⟨s,m⟩)
    · exact d.compact.isClosed.frontier_subset ((Q.skin x).mpr ⟨i,m⟩)

theorem convex (i : Index P) : Convex ℝ (patch P i) := by
  cases i with
  | inl s => exact cell_convex _ _ _
  | inr i => exact (Q.quad i).convex

theorem shared (d : Domain K) (x : X) (h : x ∈ K) :
    ∃ s : Chamber P, ∃ v ∈ (P.Region s.val).extremePoints ℝ,
      ∀ i, x ∈ patch P i → v ∈ patch P i := by
  let C := P.decomposition d
  obtain ⟨s,m⟩ := mem_iUnion.mp (C.cover.symm.subset h)
  let S := P.Region s.val
  let E := {y | ∀ i, x ∈ patch P i → y ∈ patch P i}
  have cv : Convex ℝ E := by
    intro a ha b hb r t hr ht sum i hi
    exact convex P i (ha i hi) (hb i hi) hr ht sum
  have ex : IsExtreme ℝ S E := by
    refine ⟨fun _ hy => hy (.inl s) m,?_⟩
    intro a ha b hb z hz line
    have mem : z ∈ S := hz (.inl s) m
    have both (i : Index P) (hi : x ∈ patch P i) :
        a ∈ patch P i ∧ b ∈ patch P i := by
      have e : IsExtreme ℝ S (S ∩ patch P i) := by
        cases i with
        | inl t => exact C.meet _ _
        | inr j => exact cell_face P s j
      have r := e.2 ha hb ⟨mem,hz i hi⟩ line
      exact ⟨r.1.2,r.2.2⟩
    exact ⟨fun i hi => (both i hi).1,fun i hi => (both i hi).2⟩
  exact ⟨s,HullVertices.face_has_vertex (C.compact _ s.property) (C.convex _) (C.vertices _)
    cv ex ⟨x,fun _ e => e⟩⟩

theorem sampled (d : Domain K) {V : Set X} (fin : V.Finite)
    (has : ∀ s : Chamber P, (P.Region s.val).extremePoints ℝ ⊆ V)
    (ends : ∀ j, (Q.edges j).1 ∈ V ∧ (Q.edges j).2 ∈ V)
    {test : X → X → X → Prop}
    (check : ∀ i, ∀ a ∈ V ∩ patch P i, ∀ b ∈ V ∩ patch P i,
      ∀ c ∈ V ∩ patch P i, test a b c) :
    Nonempty (Cover Q V test (Index P)) := by
  refine ⟨⟨patch P,fin,?_,covering P d,?_,?_,check⟩⟩
  · rintro (s|i)
    · exact (P.decomposition d).closed s.val
    · exact (finite_range _).isCompact_convexHull.isClosed
  · intro x hx
    obtain ⟨s,v,hv,g⟩ := shared P d x hx
    exact ⟨v,has s hv,g⟩
  · intro j
    obtain ⟨i,_,e⟩ := Q.side j
    exact ⟨(ends j).1,(ends j).2,.inr i,e.1⟩

end PolyHex.Prescribed.Unnumbered.Sampling
