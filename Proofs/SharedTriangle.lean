import PairSchedule
import PyramidPartition
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

structure Plan (Q : Grid K F q) where
  f : Fan Q
  order : Schedule Q
  mid : Fin (F/2) → X
  inner : ∀ i, mid i ∈ interior (f.body (order.number (i,true)))
  rational : ∀ i, RationalPoint (mid i)

theorem plan (d : Domain K) (ker : HasKernel K) (Q : Grid K F q) (ev : F % 2 = 0) :
    Nonempty (Plan Q) := by
  obtain ⟨f⟩ := fan d ker Q
  obtain ⟨o⟩ := schedule Q d ker ev
  choose mid inner rat using fun i =>
    PolyHex.Rational.open_choice isOpen_interior (f.full (o.number (i,true)))
  exact ⟨⟨f,o,mid,inner,rat⟩⟩

def slot (r : Reading) (k : Fin 4) : Fin 4 :=
  if r.2 then readAt r (k+1) else readAt r k

theorem slot_cases (r : Reading) (k : Fin 4) :
    (slot r k = readAt r k ∧ slot r k + 1 = readAt r (k+1)) ∨
      (slot r k = readAt r (k+1) ∧ slot r k + 1 = readAt r k) := by
  revert r k
  decide

theorem slot_inverse (r : Reading) (j : Fin 4) : ∃ k, slot r k = j := by
  revert r j
  decide

namespace Plan

variable (p : Plan Q)

def index (i : Fin (F/2)) (b : Bool) := p.order.number (i,b)
def v (i : Fin (F/2)) (b : Bool) (j : Fin 4) :=
  corner Q (p.index i b) (p.order.reading (i,b)) j
def ix (i : Fin (F/2)) (b : Bool) (j : Fin 4) := slot (p.order.reading (i,b)) j
def sideEdge (i : Fin (F/2)) (b : Bool) (j : Fin 4) :=
  Q.edge (Q.face_edge (p.index i b) (p.ix i b j))

theorem edge_eq (i b j) :
    p.sideEdge i b j = segment ℝ (p.v i b j) (p.v i b (j+1)) := by
  rw [sideEdge,Q.face_edge_eq]
  unfold ix v corner
  rcases slot_cases (p.order.reading (i,b)) j with h|h
  · rw [h.2,h.1]
  · rw [h.2,h.1,segment_symm]

theorem edge_id (i b) : Q.face_edge (p.index i b) (p.ix i b 0) = p.order.edge i := by
  apply Q.different
  change p.sideEdge i b 0 = segment ℝ _ _
  rw [p.edge_eq]
  change segment ℝ (p.v i b 0) (p.v i b 1) = _
  have h : TriangleSystem.Joins (Q.edges (p.order.edge i)) (p.v i b 0) (p.v i b 1) :=
    p.order.join i b
  rcases h with h|h
  · rw [h]
  · rw [h,segment_symm]

theorem edge_ex (i b j) :
    IsExtreme ℝ (Q.quad (p.index i b)).body (p.sideEdge i b j) := by
  rw [sideEdge,Q.face_edge_eq]
  exact (Q.quad _).sides _

theorem first_last (i b) :
    p.sideEdge i b 0 ∩ p.sideEdge i b 3 = {p.v i b 0} := by
  let V := p.v i b
  let g := Q.quad (p.index i b)
  have inj : Function.Injective V := by
    intro x y eq
    have de := g.inj eq
    exact (by decide : ∀ r : Reading, ∀ s t, readAt r s = readAt r t → s = t)
      (p.order.reading (i,b)) x y de
  have pt (k) : V k ∈ g.body.extremePoints ℝ := g.corners _
  have ex := p.edge_ex i b 3
  rw [p.edge_eq] at ex
  change IsExtreme ℝ g.body (segment ℝ (V 3) (V 0)) at ex
  have no : V 1 ∉ segment ℝ (V 3) (V 0) := by
    intro m
    rcases (mem_extremePoints_iff_forall_segment.mp (pt 1)).2 _
      (pt 3).1 _ (pt 0).1 m with e|e
    · exact (by decide : (3:Fin 4) ≠ 1) (inj e)
    · exact (by decide : (0:Fin 4) ≠ 1) (inj e)
  rw [p.edge_eq,p.edge_eq]
  change segment ℝ (V 0) (V 1) ∩ segment ℝ (V 3) (V 0) = {V 0}
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨left_mem_segment ℝ _ _,right_mem_segment ℝ _ _⟩)
  rintro _ ⟨⟨u,t,hu,ht,w,rfl⟩,m⟩
  rcases hu.eq_or_lt with e|a
  · rw [← e,zero_add] at w
    rw [← e,w,zero_smul,zero_add,one_smul] at m
    exact (no m).elim
  rcases ht.eq_or_lt with e|c
  · rw [← e,add_zero] at w
    rw [← e,w,zero_smul,add_zero,one_smul]
    exact mem_singleton _
  exact (no (ex.2 (pt 0).1 (pt 1).1 m ⟨u,t,a,c,w,rfl⟩).2).elim

theorem shared (d : Domain K) (i) :
    p.f.body (p.index i false) ∩ p.f.body (p.index i true) =
      p.f.side (p.index i true) (p.ix i true 0) := by
  have ne : p.index i false ≠ p.index i true := by
    intro h
    exact Bool.false_ne_true (congrArg Prod.snd (p.order.number.injective h))
  have matchEdge := (p.edge_id i false).trans (p.edge_id i true).symm
  obtain ⟨a,b⟩ := p.f.common d ne matchEdge
  exact a.trans b

theorem walls (d : Domain K) (i b) :
    p.f.side (p.index i b) (p.ix i b 0) ∩ p.f.side (p.index i b) (p.ix i b 3) =
      segment ℝ p.f.z (p.v i b 0) := by
  have sub (j) : p.sideEdge i b j ⊆ frontier K :=
    fun x hx => (Q.skin x).mpr ⟨_,(p.edge_ex i b j).1 hx⟩
  have cv (j) : Convex ℝ (p.sideEdge i b j) := by rw [p.edge_eq];exact convex_segment _ _
  have e := Cone.cone_inter d.compact.isClosed p.f.visible (sub 0) (sub 3)
  rw [Cone.cone_hull _ (cv 0),Cone.cone_hull _ (cv 3),p.first_last,
    Cone.cone_hull _ (convex_singleton _),convexHull_pair] at e
  exact e

end Plan
end PolyHex.Prescribed.Unnumbered.Pairing
