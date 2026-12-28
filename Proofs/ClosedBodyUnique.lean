import Enclosed
import IdentifyRegion

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

open PlaneCut Decode
variable {D : Set X} {I : Type} [Fintype I] (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ)

/-- The side and gap arguments of UniqueSolid need regular closedness
and compactness only. In particular no local chart is used. -/
theorem body_sides {z : X} {U : Set X} (op : IsOpen U) (cv : Convex ℝ U) (hz : z ∈ U)
    (cl : ClosedBody K) (fr : z ∈ frontier K) {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (d : ℝ)
    (plane : ∀ w ∈ U, w ∈ frontier K → L w = d)
    {x y} (hx : x ∈ U) (hy : y ∈ U) (nx : L x ≠ d) (ny : L y ≠ d) :
    (x ∈ K ↔ y ∈ K) ↔ (L x < d ↔ L y < d) := by
  have same {u v} (a : u ∈ U) (b : v ∈ U) (m : L u ≠ d) (n : L v ≠ d)
      (e : L u < d ↔ L v < d) : u ∈ K ↔ v ∈ K := by
    by_cases k : L u < d
    · exact constant cl.compact.isClosed ((cv.inter (convex_halfSpace_lt L.isLinear d)).isPreconnected)
        (fun p h q => h.2.ne (plane p h.1 q)) ⟨a,k⟩ ⟨b,e.mp k⟩
    · exact constant cl.compact.isClosed ((cv.inter (convex_halfSpace_gt L.isLinear d)).isPreconnected)
        (fun p h q => h.2.ne' (plane p h.1 q))
        ⟨a,lt_of_le_of_ne (le_of_not_gt k) m.symm⟩
        ⟨b,lt_of_le_of_ne (le_of_not_gt (mt e.mpr k)) n.symm⟩
  refine ⟨fun eq => ?_,same hx hy nx ny⟩
  have all {w} (hw : w ∈ U) (nw : L w ≠ d) (bad : ¬ (L x < d ↔ L y < d)) :
      w ∈ K ↔ x ∈ K := by
    by_cases a : L w < d ↔ L x < d
    · exact same hw hx nw nx a
    · have b : L w < d ↔ L y < d := by tauto
      exact (same hw hy nw ny b).trans eq.symm
  by_contra bad
  obtain ⟨u,nu,hu,inside⟩ := off_in isOpen_interior op hz
    (show z ∈ closure (interior K) from cl.solid.symm.subset (cl.compact.isClosed.frontier_subset fr)) nz d
  obtain ⟨v,nv,hv,out⟩ := off_in cl.compact.isClosed.isOpen_compl op hz
    (show z ∈ closure Kᶜ from by rw [closure_compl]; exact fr.2) nz d
  exact out ((all hv nv bad).mpr ((all hu nu bad).mp (interior_subset inside)))

theorem open_gap (a : ClosedBody K) (b : ClosedBody D) : IsOpen (gap K D) :=
  (isOpen_interior.inter b.compact.isClosed.isOpen_compl).union
    (isOpen_interior.inter a.compact.isClosed.isOpen_compl)

theorem frontier_gap (a : ClosedBody K) (b : ClosedBody D) (e : frontier K = frontier D) {z}
    (hz : z ∈ frontier (closure (gap K D))) : z ∈ frontier K := by
  have c : z ∈ closure (gap K D) := isClosed_closure.frontier_subset hz
  have no : z ∉ gap K D :=
    fun h => hz.2 (interior_mono subset_closure ((open_gap a b).interior_eq.symm.subset h))
  unfold gap at c no
  rw [closure_union] at c
  have hit {A T : Set X} (d : ClosedBody A) (_k : ClosedBody T) (h : z ∈ closure (interior A ∩ Tᶜ))
      (n : z ∉ interior A ∩ Tᶜ) : z ∈ frontier A ∨ z ∈ frontier T := by
    have u : z ∈ A := d.solid.subset (closure_mono inter_subset_left h)
    have v : z ∈ closure Tᶜ := closure_mono inter_subset_right h
    rw [closure_compl] at v
    by_cases i : z ∈ interior A
    · exact Or.inr ⟨subset_closure (by_contra fun j => n ⟨i,j⟩),v⟩
    · exact Or.inl ⟨subset_closure u,i⟩
  rcases c with h|h
  · exact (hit a b h (fun i => no (Or.inl i))).elim id (fun q => e.symm.subset q)
  · exact (hit b a h (fun i => no (Or.inr i))).elim (fun q => e.symm.subset q) id

theorem impossible_wall (a : ClosedBody K) (b : ClosedBody D) (e : frontier K = frontier D) {z}
    (hz : z ∈ frontier (closure (gap K D))) {U} (op : IsOpen U) (cv : Convex ℝ U) (h : z ∈ U)
    {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (d : ℝ) (plane : ∀ w ∈ U, w ∈ frontier K → L w = d) :
    False := by
  have fr := frontier_gap a b e hz
  obtain ⟨x,nx,hx,xg⟩ := off_in (open_gap a b) op h (isClosed_closure.frontier_subset hz) nz d
  obtain ⟨y,ny,hy,yg⟩ := off_in isClosed_closure.isOpen_compl op h
    (show z ∈ closure (closure (gap K D))ᶜ from by rw [closure_compl]; exact hz.2) nz d
  have agree : (x ∈ K ↔ y ∈ K) ↔ (x ∈ D ↔ y ∈ D) :=
    (body_sides op cv h a fr nz d plane hx hy nx ny).trans
      (body_sides op cv h b (e.subset fr) nz d (by rw [← e]; exact plane) hx hy nx ny).symm
  have diff : ¬ (x ∈ K ↔ x ∈ D) := by
    intro both
    rcases xg with u|u
    · exact u.2 (both.mp (interior_subset u.1))
    · exact u.2 (both.mpr (interior_subset u.1))
  have same : y ∈ K ↔ y ∈ D := by
    have nf : y ∉ frontier K := fun q => ny (plane y hy q)
    have nd : y ∉ frontier D := by rwa [← e]
    constructor
    · intro k
      have i : y ∈ interior K := by_contra fun j => nf ⟨subset_closure k,j⟩
      exact by_contra fun j => yg (subset_closure (Or.inl ⟨i,j⟩))
    · intro k
      have i : y ∈ interior D := by_contra fun j => nd ⟨subset_closure k,j⟩
      exact by_contra fun j => yg (subset_closure (Or.inr ⟨i,j⟩))
  exact diff (by tauto)

theorem equal_regions (a : ClosedBody K) (b : ClosedBody D) (e : frontier K = frontier D)
    (nz : ∀ i, L i ≠ 0) (skin : ∀ w ∈ frontier K, ∃ i, L i w = d i) : K = D := by
  have empty : ¬ (gap K D).Nonempty := by
    intro ne
    obtain ⟨x,hx,g⟩ := (PlaneCut.generic_dense L d nz).exists_mem_open (open_gap a b) ne
    have sub : gap K D ⊆ K ∪ D := by
      rintro u (h|h)
      · exact Or.inl (interior_subset h.1)
      · exact Or.inr (interior_subset h.1)
    have large := a.compact.union b.compact
    have out : (K ∪ D)ᶜ.Nonempty := by
      rw [nonempty_compl]
      exact large.ne_univ
    obtain ⟨y,good,off⟩ := (transverse L d hx).exists_mem_open large.isClosed.isOpen_compl out
    have cut : ∃ z ∈ segment ℝ x y, z ∈ frontier (closure (gap K D)) := by
      by_contra no
      exact off (closure_minimal sub large.isClosed
        ((constant isClosed_closure (convex_segment x y).isPreconnected
          (fun _ hz f => no ⟨_,hz,f⟩) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)).mp
          (subset_closure g)))
    obtain ⟨z,hz,hit⟩ := cut
    obtain ⟨i,hi⟩ := skin z (frontier_gap a b e hit)
    obtain ⟨U,op,cv,p,q⟩ := on_one L d i (good z hz i hi)
    exact impossible_wall a b e hit op cv p (nz i) (d i) (fun w hw f => q w hw (skin w f))
  have u : interior K ⊆ D := fun x hx => by_contra fun no => empty ⟨x,Or.inl ⟨hx,no⟩⟩
  have v : interior D ⊆ K := fun x hx => by_contra fun no => empty ⟨x,Or.inr ⟨hx,no⟩⟩
  exact Subset.antisymm (a.solid.symm.subset.trans (closure_minimal u b.compact.isClosed))
    (b.solid.symm.subset.trans (closure_minimal v a.compact.isClosed))

end PolyHex.Prescribed.Unnumbered.PL.Winding
