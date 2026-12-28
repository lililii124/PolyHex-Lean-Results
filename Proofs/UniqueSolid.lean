import HexGF2
import CutGrid
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Decode
open PlaneCut
variable {D : Set X}

/-- A connected set missing the frontier has constant membership. -/
theorem constant {S} (cl : IsClosed K) (pre : IsPreconnected S)
    (avoid : ∀ z ∈ S, z ∉ frontier K) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    x ∈ K ↔ y ∈ K := by
  have inU {z} (hz : z ∈ S) (h : z ∈ K) : z ∈ interior K :=
    by_contra fun bad => avoid z hz ⟨subset_closure h,bad⟩
  have sub : S ⊆ interior K ∪ Kᶜ := fun z hz =>
    (em (z ∈ K)).imp (inU hz) id
  have inside {z} (hz : z ∈ S) (m : z ∈ K) : S ⊆ interior K :=
    IsPreconnected.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
      (Set.disjoint_left.mpr (fun _ a b => b (interior_subset a))) sub ⟨z,hz,inU hz m⟩ pre
  exact ⟨fun h => interior_subset (inside hx h hy),fun h => interior_subset (inside hy h hx)⟩

theorem off_in {z : X} {O U : Set X} (op : IsOpen O) (u : IsOpen U) (hz : z ∈ U)
    (hit : z ∈ closure O) {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (d : ℝ) :
    ∃ x, L x ≠ d ∧ x ∈ U ∧ x ∈ O := by
  obtain ⟨x,n,a⟩ := (off_dense nz d).exists_mem_open (u.inter op)
    ((mem_closure_iff.mp hit) U u hz)
  exact ⟨x,n,a⟩

theorem sides {z : X} {U : Set X} (op : IsOpen U) (cv : Convex ℝ U) (hz : z ∈ U)
    (cl : Domain K) (fr : z ∈ frontier K) {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (d : ℝ)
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

def gap (K D : Set X) : Set X := (interior K ∩ Dᶜ) ∪ (interior D ∩ Kᶜ)

theorem gap_open (a : Domain K) (b : Domain D) : IsOpen (gap K D) :=
  (isOpen_interior.inter b.compact.isClosed.isOpen_compl).union
    (isOpen_interior.inter a.compact.isClosed.isOpen_compl)

theorem gap_frontier (a : Domain K) (b : Domain D) (e : frontier K = frontier D) {z}
    (hz : z ∈ frontier (closure (gap K D))) : z ∈ frontier K := by
  have c : z ∈ closure (gap K D) := isClosed_closure.frontier_subset hz
  have no : z ∉ gap K D :=
    fun h => hz.2 (interior_mono subset_closure ((gap_open a b).interior_eq.symm.subset h))
  unfold gap at c no
  rw [closure_union] at c
  have hit {A T : Set X} (d : Domain A) (_k : Domain T) (h : z ∈ closure (interior A ∩ Tᶜ))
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

theorem no_wall (a : Domain K) (b : Domain D) (e : frontier K = frontier D) {z}
    (hz : z ∈ frontier (closure (gap K D))) {U} (op : IsOpen U) (cv : Convex ℝ U) (h : z ∈ U)
    {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (d : ℝ) (plane : ∀ w ∈ U, w ∈ frontier K → L w = d) :
    False := by
  have fr := gap_frontier a b e hz
  obtain ⟨x,nx,hx,xg⟩ := off_in (gap_open a b) op h (isClosed_closure.frontier_subset hz) nz d
  obtain ⟨y,ny,hy,yg⟩ := off_in isClosed_closure.isOpen_compl op h
    (show z ∈ closure (closure (gap K D))ᶜ from by rw [closure_compl]; exact hz.2) nz d
  have agree : (x ∈ K ↔ y ∈ K) ↔ (x ∈ D ↔ y ∈ D) :=
    (sides op cv h a fr nz d plane hx hy nx ny).trans
      (sides op cv h b (e.subset fr) nz d (by rw [← e]; exact plane) hx hy nx ny).symm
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

end Decode
end PolyHex.Prescribed.Unnumbered
