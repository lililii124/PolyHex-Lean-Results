import HexInput
import AtlasCost
import CommonVertices
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open Parity
local infixl:65 " ⊕₂ " => addBit

theorem encode_rational (d : Domain K) (s : Surface K B) (h : RationalSurface B) :
    ∃ w, Represents w K B := by
  classical
  obtain ⟨_,Q,L⟩ := s.grid
  let g := fun p : _ × Fin 4 => (Q.quad p.1).v p.2
  let V := range g
  letI : Fintype V := (finite_range g).fintype
  let e := Fintype.equivFin V
  have rat (i) : RationalPoint (e.symm i).val := by
    obtain ⟨p,hp⟩ := (e.symm i).property
    rw [← hp]
    exact (L.rational.mp h) p.1 p.2
  choose coord hc using fun i j => rat i j
  let face := fun i j => e ⟨g (i,j),mem_range_self _⟩
  let w : HexInput := ⟨_,_,coord,face⟩
  have xyz (i) : w.xyz i = (e.symm i).val := funext (hc i)
  have loop (i) : w.loop i = (Q.quad i).v := by
    funext j
    change w.xyz (e _) = _
    rw [xyz,e.symm_apply_apply]
  refine ⟨w,d,s,?_,?_,?_,?_⟩
  · intro i j eq
    rw [xyz,xyz] at eq
    exact e.symm.injective (Subtype.ext eq)
  · intro i j eq
    rw [loop,loop] at eq
    exact Lists.injective Q eq
  · intro v
    simp only [loop,L v]
  · intro a
    obtain ⟨⟨i,j⟩,hp⟩ := (e.symm a).property
    refine ⟨i,j,?_⟩
    change e _ = a
    exact e.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext hp)

theorem Represents.spec {w : HexInput} (h : Represents w K B) :
    RationalSurface B ∧ B.card = w.nf := by
  have lists := h.2.2.2.2.1
  constructor
  · intro v hv j k
    obtain ⟨i,rfl⟩ := (lists v).mp hv
    exact ⟨w.point (w.face i j) k,rfl⟩
  · let e : Fin w.nf ↪ Tuple := ⟨w.loop,h.2.2.2.1⟩
    have eq : B = Finset.univ.map e := by
      ext v
      rw [Finset.mem_map,lists]
      exact ⟨fun ⟨i,p⟩ => ⟨i,Finset.mem_univ _,p⟩,fun ⟨i,_,p⟩ => ⟨i,p⟩⟩
    rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem Represents.unique {w : HexInput} {D : Set X} {A : Finset Tuple}
    (h : Represents w K B) (k : Represents w D A) : B = A := by
  ext v
  rw [h.2.2.2.2.1,k.2.2.2.2.1]

variable {F q N : ℕ} {Q : Grid K F q} {diag : Fin F → Bool} (t : Compatible Q diag N)

def tetComplex : TetCover N K := ⟨t.vertices,t.independent,t.contact,t.nodup,by
  ext x
  rw [mem_iUnion,t.cover]⟩

theorem tet_common (x : X) (hx : x ∈ K) :
    ∃ y, ∀ i, x ∈ Tet (t.vertices i) → y ∈ range (t.vertices i) := by
  obtain ⟨i,hi⟩ := (t.cover x).mp hx
  let S : Set X := {z | ∀ j, x ∈ Tet (t.vertices j) → z ∈ Tet (t.vertices j)}
  have ex : IsExtreme ℝ (Tet (t.vertices i)) S := by
    refine ⟨fun _ hy => hy i hi,?_⟩
    intro a ha b hb z hz seg
    have pair (j) (hj : x ∈ Tet (t.vertices j)) :=
      (t.contact i j).2 ha hb ⟨hz i hi,hz j hj⟩ seg
    exact ⟨fun j hj => (pair j hj).1.2,fun j hj => (pair j hj).2.2⟩
  have found : ∃ k, t.vertices i k ∈ S := by
    by_contra no
    have sub : range (t.vertices i) ⊆ Tet (t.vertices i) \ S := by
      rintro _ ⟨u,rfl⟩
      exact ⟨subset_convexHull ℝ _ (mem_range_self u),fun e => no ⟨u,e⟩⟩
    exact (convexHull_min sub (ex.convex_diff (convex_convexHull ℝ _)) hi).2 (fun _ h => h)
  obtain ⟨k,hk⟩ := found
  exact ⟨_,fun j hj => (tetComplex t).vertex_transfer (i:=i) (j:=j) (mem_range_self k) (hk j hj)⟩

namespace ClosedBits
variable {t} {φ : X → X → Bool} (p : ClosedBits t φ)
include p

theorem diff (i) {x y} (a : x ∈ range (t.vertices i)) (b : y ∈ range (t.vertices i)) :
    φ (t.vertices i 0) x ⊕₂ φ (t.vertices i 0) y = φ x y := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  have h := p.triangle i 0 u v
  rw [Around,p.symm (t.vertices i v) (t.vertices i 0)] at h
  exact (by decide : ∀ a b c : Bool, a ⊕₂ b ⊕₂ c = false → a ⊕₂ c = b) _ _ _ h

theorem even (d : Domain K) : Singular.EvenBoundaries K Q.edges := by
  let A : Atlas K (Fin N) :=
    { patch := fun i => Tet (t.vertices i)
      vert := fun i => range (t.vertices i)
      closed := fun _ => (finite_range _).isCompact_convexHull.isClosed
      finite := fun _ => finite_range _
      cover := t.cover
      common := tet_common t
      transfer := fun i j _ hi hj => (tetComplex t).vertex_transfer (i:=i) (j:=j) hi hj
      label := fun i => φ (t.vertices i 0)
      agree := fun i j _ a _ b c e => (p.diff i a b).trans (p.diff j c e).symm }
  intro v bound
  obtain ⟨chain,h⟩ := bound
  obtain ⟨δ,pos,f,hs,hc,values⟩ := A.local_cost d.compact
  obtain ⟨n,hn⟩ := Singular.chain_eventually chain pos hs hc
  have test : Singular.Test (Singular.cost f n) :=
    ⟨fun g => Singular.cost_congr f n g,Singular.cost_rev hs n⟩
  have val (j) : Singular.cost f n (Singular.line (Q.edges j).1 (Q.edges j).2) = true := by
    obtain ⟨i,a,b,x,y⟩ := t.toRefined.edge_realized j (by rw [t.empty_extra]; simp)
    have u : (Q.edges j).1 ∈ range (t.vertices i) := ⟨a,x⟩
    have w : (Q.edges j).2 ∈ range (t.vertices i) := ⟨b,y⟩
    have sub : Q.edge j ⊆ Tet (t.vertices i) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ u) (subset_convexHull ℝ _ w)
    exact (values i _ _ u w sub n).trans ((p.diff i u w).trans (p.original j))
  have eq := h _ test
  rw [hn n le_rfl,funext val,Necessity.dot_ones] at eq
  exact eq.symm
end ClosedBits

theorem hex_gf2_iff (d : Domain K) :
    (∃ φ, ClosedBits t φ) ↔ Singular.EvenBoundaries K Q.edges := by
  refine ⟨fun ⟨_,p⟩ => p.even d,fun h => ?_⟩
  obtain ⟨E⟩ := Singular.extend_singular h
  refine ⟨Marking.edge E,Marking.symmetric E,E.one,fun f => Marking.diagonals_zero E
    d.compact.isClosed f _,?_⟩
  intro i a b c
  have inside : Tet (t.vertices i) ⊆ K := fun x hx => (t.cover x).mpr ⟨i,hx⟩
  exact Marking.triangle E (convex_convexHull ℝ _) inside (subset_convexHull ℝ _ (mem_range_self a))
    (subset_convexHull ℝ _ (mem_range_self b)) (subset_convexHull ℝ _ (mem_range_self c))

theorem mesh_iff_gf2 (d : Domain K) (l : Lists Q B) :
    (∃ C, Mesh K B C) ↔ F % 2 = 0 ∧ ∃ φ, ClosedBits t φ := by
  rw [mesh_iff_cycles d l.surface,l.cycles,← Q.conditions_iff_unordered,
    Q.translation d.compact.isClosed,hex_gf2_iff t d]
end PolyHex.Prescribed.Unnumbered
