import HexGF2

namespace PolyHex.Prescribed.Unnumbered.Sampling
open Set Cubical BoundaryQuads Parity
local infixl:65 " ⊕₂ " => addBit
variable {K : Set X} {B : Finset Tuple} {F q : ℕ} {Q : Grid K F q}
  {V : Set X} {test : X → X → X → Prop} {I : Type}

/-- A test can impose more triangles than those used by the cover.
Each positive answer must have a convex witness in the region. -/
def Sound (K V : Set X) (test : X → X → X → Prop) :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, test a b c →
    ∃ S ⊆ K, Convex ℝ S ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S

structure Cover (Q : Grid K F q) (V : Set X) (test : X → X → X → Prop) (I : Type) where
  patch : I → Set X
  finite : V.Finite
  closed : ∀ i, IsClosed (patch i)
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ patch i
  common : ∀ x ∈ K, ∃ v ∈ V, ∀ i, x ∈ patch i → v ∈ patch i
  corners : ∀ j, (Q.edges j).1 ∈ V ∧ (Q.edges j).2 ∈ V ∧ ∃ i, Q.edge j ⊆ patch i
  check : ∀ i, ∀ a ∈ V ∩ patch i, ∀ b ∈ V ∩ patch i, ∀ c ∈ V ∩ patch i, test a b c

structure Bits (Q : Grid K F q) (V : Set X) (test : X → X → X → Prop)
    (φ : X → X → Bool) : Prop where
  symm : ∀ x ∈ V, ∀ y ∈ V, φ x y = φ y x
  outer : ∀ j, φ (Q.edges j).1 (Q.edges j).2 = true
  triple : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, test a b c → Around φ a b c

variable [Finite I] (C : Cover Q V test I) {φ : X → X → Bool}

include C in
theorem even (d : Domain K) (h : Bits Q V test φ) : Singular.EvenBoundaries K Q.edges := by
  classical
  let T := fun i => V ∩ C.patch i
  let anchor (i) := if p : (T i).Nonempty then p.choose else (0:X)
  have diff (i) {x y} (a : x ∈ T i) (b : y ∈ T i) :
      φ (anchor i) x ⊕₂ φ (anchor i) y = φ x y := by
    have u : anchor i ∈ T i := by
      have ne : (T i).Nonempty := ⟨x,a⟩
      unfold anchor
      rw [dif_pos ne]
      exact ne.choose_spec
    have e := h.triple _ u.1 _ a.1 _ b.1 (C.check i _ u _ a _ b)
    rw [Around,h.symm _ b.1 _ u.1] at e
    exact (by decide : ∀ a b c : Bool, a ⊕₂ b ⊕₂ c = false → a ⊕₂ c = b) _ _ _ e
  let A : Atlas K I :=
    { patch := C.patch
      vert := T
      closed := C.closed
      finite := fun _ => C.finite.subset inter_subset_left
      cover := C.cover
      common := by
        intro x hx
        obtain ⟨v,hv,g⟩ := C.common x hx
        exact ⟨v,fun i hi => ⟨hv,g i hi⟩⟩
      transfer := fun _ _ _ a b => ⟨a.1,b⟩
      label := fun i => φ (anchor i)
      agree := fun i j _ a _ b c e => (diff i a b).trans (diff j c e).symm }
  intro v bound
  obtain ⟨chain,b⟩ := bound
  obtain ⟨δ,pos,f,hs,hc,values⟩ := A.local_cost d.compact
  obtain ⟨n,hn⟩ := Singular.chain_eventually chain pos hs hc
  have valid : Singular.Test (Singular.cost f n) :=
    ⟨fun g => Singular.cost_congr f n g,Singular.cost_rev hs n⟩
  have val (j) : Singular.cost f n (Singular.line (Q.edges j).1 (Q.edges j).2) = true := by
    obtain ⟨l,r,i,sub⟩ := C.corners j
    have u : (Q.edges j).1 ∈ T i := ⟨l,sub (left_mem_segment _ _ _)⟩
    have w : (Q.edges j).2 ∈ T i := ⟨r,sub (right_mem_segment _ _ _)⟩
    exact (values i _ _ u w sub n).trans ((diff i u w).trans (h.outer j))
  have eq := b _ valid
  rw [hn n le_rfl,funext val,Necessity.dot_ones] at eq
  exact eq.symm

include C in
theorem criterion (d : Domain K) (l : Lists Q B) (s : Sound K V test) :
    (∃ D, Mesh K B D) ↔ F % 2 = 0 ∧ ∃ φ, Bits Q V test φ := by
  rw [mesh_iff_cycles d l.surface,l.cycles,← Q.conditions_iff_unordered,
    Q.translation d.compact.isClosed]
  apply and_congr_right
  intro _
  refine ⟨fun h => ?_,fun ⟨_,p⟩ => even C d p⟩
  obtain ⟨E⟩ := Singular.extend_singular h
  refine ⟨Marking.edge E,fun x _ y _ => Marking.symmetric E x y,E.one,?_⟩
  intro a u b v c w m
  obtain ⟨S,sub,cv,ha,hb,hc⟩ := s a u b v c w m
  exact Marking.triangle E cv sub ha hb hc

end PolyHex.Prescribed.Unnumbered.Sampling
