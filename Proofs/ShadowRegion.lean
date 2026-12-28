import ShadowSum

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Apex
variable (p : Apex Q) {x : X}

/-- Odd coverage on the complement of all pyramid boundaries. -/
noncomputable def value (x : X) : Bit := ∑ f, bit (x ∈ p.cell f)
def clear (x : X) := ∀ f, x ∉ frontier (p.cell f)
def oddPart := {x : X | p.clear x ∧ p.value x = 1}
def region := closure p.oddPart

theorem around (h : p.clear x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ w ∈ U, p.clear w ∧ p.value w = p.value x := by
  let W := (⋃ f, frontier (p.cell f))ᶜ
  have op : IsOpen W := (isClosed_iUnion_of_finite fun f =>
    (isClosed_frontier : IsClosed (frontier (p.cell f)))).isOpen_compl
  have hx : x ∈ W := fun m => let ⟨f,e⟩ := mem_iUnion.mp m; h f e
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp op x hx
  have free (w) (b : w ∈ Metric.ball x r) : p.clear w :=
    fun f m => sub b (mem_iUnion.mpr ⟨f,m⟩)
  refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self pos,fun w b => ⟨free w b,?_⟩⟩
  apply Finset.sum_congr rfl
  intro f _
  exact bit_eq.mpr (Decode.constant (p.domain f).compact.isClosed (convex_ball x r).isPreconnected
    (fun y m => free y m f) b (Metric.mem_ball_self pos))

theorem odd_open : IsOpen p.oddPart := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x h
  obtain ⟨U,o,m,r⟩ := p.around h.1
  exact ⟨U,fun w b => ⟨(r w b).1,(r w b).2.trans h.2⟩,o,m⟩

theorem compact : IsCompact p.region := by
  have c : IsCompact (⋃ f, p.cell f) := isCompact_iUnion fun f => (p.domain f).compact
  refine c.of_isClosed_subset isClosed_closure (closure_minimal ?_ c.isClosed)
  intro x h
  by_contra out
  have e : p.value x = 0 :=
    Finset.sum_eq_zero fun f _ => bit_not (fun m => out (mem_iUnion.mpr ⟨f,m⟩))
  exact one_ne_zero (h.2.symm.trans e)

theorem regular : closure (interior p.region) = p.region := by
  apply Subset.antisymm (closure_minimal interior_subset p.compact.isClosed)
  exact closure_mono (interior_maximal subset_closure p.odd_open)

theorem inside (h : p.clear x) : x ∈ p.region ↔ p.value x = 1 := by
  refine ⟨fun m => ?_,fun e => subset_closure (show x ∈ p.oddPart from ⟨h,e⟩)⟩
  obtain ⟨U,o,n,r⟩ := p.around h
  obtain ⟨w,b,a⟩ := mem_closure_iff.mp m U o n
  exact (r w b).2.symm.trans a.2

theorem covered (m : x ∈ frontier p.region) : ∃ i, x ∈ p.tile i := by
  by_contra no
  have h : p.clear x := by
    intro f t
    obtain ⟨j,r⟩ := p.skin f t
    exact no ⟨(f,j),r⟩
  have z : x ∈ p.oddPart := ⟨h,(p.inside h).mp (p.compact.isClosed.frontier_subset m)⟩
  exact m.2 (interior_maximal (show p.oddPart ⊆ p.region from subset_closure) p.odd_open z)

end Apex

end PolyHex.Prescribed.Unnumbered.PL.Winding
