import ClearSegment
import Puncture

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}

def bad (K : Set X) := {x ∈ K | ¬ Local K x}

theorem interior_local (h : p ∈ interior K) : Local K p := by
  obtain ⟨r,u,v⟩ := Metric.isOpen_iff.mp isOpen_interior p h
  refine ⟨r,u,?_⟩
  rw [inter_eq_self_of_subset_right (v.trans interior_subset)]
  exact convex_ball _ _

/-- Only failures of local convexity met by a complete interior-to-interior
chord starting at a can obstruct the propagation argument. -/
def blocked (K : Set X) (a : X) :=
  {z | ¬ Local K z ∧ ∃ y ∈ interior K, z ∈ segment ℝ a y ∧ segment ℝ a y ⊆ K}

theorem blocked_sub (a) : blocked K a ⊆ bad K := by
  rintro z ⟨n,y,_,m,h⟩
  exact ⟨h m,n⟩

theorem shadow (d : Domain K) {a : X} (fin : (blocked K a).Finite) (m : a ∈ interior K) :
    Thin ((closure (reach (interior K) a) ∩
      closure (interior K ∩ (closure (reach (interior K) a))ᶜ)) ∩ interior K) := by
  let L := fun z : X => (affineSpan ℝ ({a,z} : Set X) : Set X)
  refine ⟨L '' blocked K a,fin.image _,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact collinear_of_span (collinear_pair ℝ a z) (Subset.refl _)
  rintro y ⟨⟨f,g⟩,k⟩
  have weak : segment ℝ a y ⊆ K :=
    closure_minimal (show reach (interior K) a ⊆ reach K a from
      fun _ h => Subset.trans h interior_subset) (reach_closed d.compact.isClosed a) f
  have no : y ∉ reach (interior K) a := by
    intro h
    obtain ⟨z,u,_,out⟩ := mem_closure_iff.mp g _ (reach_open isOpen_interior a) h
    exact out (subset_closure u)
  have ex : ∃ z ∈ segment ℝ a y, ¬ Local K z := by
    by_contra! reg
    exact no (chord m k weak reg)
  obtain ⟨z,hz,miss⟩ := ex
  have ne : a ≠ z := fun e => miss (e ▸ interior_local m)
  refine mem_sUnion.mpr ⟨L z,⟨z,⟨miss,y,k,hz,weak⟩,rfl⟩,?_⟩
  exact (mem_segment_iff_wbtw.mp hz).collinear.mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) ne

theorem interior_join {V W : Set X} (o : IsOpen V) (j : IsOpen W)
    (h : ∀ x ∈ V, ∀ y ∈ W, segment ℝ x y ⊆ K) {x y} (a : x ∈ V) (b : y ∈ W) :
    segment ℝ x y ⊆ interior K := by
  rintro z ⟨r,t,i,k,e,eq⟩
  let R := {u | x + (u-z) ∈ V} ∩ {u | y + (u-z) ∈ W}
  have op : IsOpen R :=
    (o.preimage (continuous_const.add (continuous_id.sub continuous_const))).inter
      (j.preimage (continuous_const.add (continuous_id.sub continuous_const)))
  refine interior_maximal ?_ op (show z ∈ R by simp [R,a,b])
  intro u m
  refine h _ m.1 _ m.2 ⟨r,t,i,k,e,?_⟩
  change r • (x+(u-z)) + t • (y+(u-z)) = u
  rw [smul_add,smul_add,add_add_add_comm,eq,← add_smul,e,one_smul,add_sub_cancel]

theorem local_kernel (d : Domain K) (m : p ∈ K) (c : Local K p) : LocalKernel K p := by
  obtain ⟨r,u,b⟩ := c
  have v := Metric.mem_ball_self (x:=p) u
  have near : p ∈ closure (Metric.ball p r ∩ interior K) :=
    Metric.isOpen_ball.inter_closure ⟨v,d.solid.symm.subset m⟩
  exact ⟨_,_,Metric.isOpen_ball,v,Metric.isOpen_ball.inter isOpen_interior,near,fun x hx y hy =>
    (b.segment_subset ⟨hx.2,hx.1⟩ ⟨interior_subset hy.2,hy.1⟩).trans inter_subset_left⟩

theorem no_crossing {S T : Set X} (o : IsOpen S) (r : IsOpen T)
    (s : S ⊆ interior K) (t : T ⊆ interior K)
    (h : K = closure S ∪ closure T) (thin : Thin ((closure S ∩ closure T) ∩ interior K))
    (m : p ∈ closure S ∩ closure T) (a : LocalKernel K p) : False := by
  obtain ⟨D,W,od,pd,ow,pw,v⟩ := a
  have pick {V : Set X} (oo : IsOpen V) (sub : V ⊆ interior K) (n : p ∈ closure V) :
      ∃ x ∈ D ∩ interior K, x ∈ V ∧ x ∉ (closure S ∩ closure T) ∩ interior K := by
    have meet := mem_closure_iff.mp n _ od pd
    obtain ⟨x,b,inside,ok⟩ := thin.dense.exists_mem_open (od.inter oo) meet
    exact ⟨x,⟨inside,sub ok⟩,ok,b⟩
  obtain ⟨x,ix,sx,fx⟩ := pick o s m.1
  obtain ⟨y,iy,ty,fy⟩ := pick r t m.2
  obtain ⟨z,iz,ax,by'⟩ := thin.joint_avoid fx fy ow (Nonempty.of_closure ⟨p,pw⟩)
  let R := segment ℝ x z ∪ segment ℝ y z
  have pc : IsPreconnected R := IsPreconnected.union z (right_mem_segment _ _ _)
    (right_mem_segment _ _ _) (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
  have seg {u} (b : u ∈ D ∩ interior K) : segment ℝ u z ⊆ interior K :=
    interior_join (od.inter isOpen_interior) ow
      (fun x a => v x ⟨a.1,interior_subset a.2⟩) b iz
  have sub : R ⊆ interior K := union_subset (seg ix) (seg iy)
  obtain ⟨w,hw,hit⟩ := isPreconnected_closed_iff.mp pc (closure S) (closure T)
    isClosed_closure isClosed_closure (sub.trans (interior_subset.trans h.subset))
    ⟨x,Or.inl (left_mem_segment _ _ _),subset_closure sx⟩
    ⟨y,Or.inr (left_mem_segment _ _ _),subset_closure ty⟩
  exact hw.elim (fun a => disjoint_left.mp ax a ⟨hit,sub hw⟩)
    (fun b => disjoint_left.mp by' b ⟨hit,sub hw⟩)

end PolyHex.Prescribed.Unnumbered.Unbent
