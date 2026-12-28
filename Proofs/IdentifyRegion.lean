import UniqueSolid
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Decode
open PlaneCut
variable {D : Set X} {I : Type} [Fintype I] (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ)

/-- Generic destinations avoid simultaneous crossings of different planes. -/
theorem transverse {x} (x0 : ∀ i, L i x ≠ d i) :
    Dense {y : X | ∀ z ∈ segment ℝ x y, ∀ i, L i z = d i →
        ∀ j, L j z = d j → ∀ w, L j w = d j → L i w = d i} := by
  classical
  let F := fun i => (d i - L i x)⁻¹ • L i
  have norm (i) (w : X) : F i (w-x) = 1 ↔ L i w = d i := by
    have ne : d i - L i x ≠ 0 := sub_ne_zero.mpr (x0 i).symm
    change (d i - L i x)⁻¹ * L i (w-x) = 1 ↔ _
    rw [map_sub,mul_comm,← div_eq_mul_inv,div_eq_iff ne,one_mul,sub_left_inj]
  let J := {p : I × I // F p.1 ≠ F p.2}
  let M : J → X →ₗ[ℝ] ℝ := fun p => F p.val.1 - F p.val.2
  have nz (j) : M j ≠ 0 := sub_ne_zero.mpr j.property
  apply (PlaneCut.generic_dense M (fun j => M j x) nz).mono
  intro y gen z hz i ei j ej w ew
  have eq : F i = F j := by
    by_contra bad
    let p : J := ⟨(i,j),bad⟩
    have val : M p (z-x) = 0 := sub_eq_zero.mpr
      (((norm i z).mpr ei).trans ((norm j z).mpr ej).symm)
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,_,rfl⟩ := hz
    have nt : t ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at ei
      exact x0 i ei
    rw [AffineMap.lineMap_apply_module',add_sub_cancel_right,map_smul,smul_eq_mul] at val
    have zero := (mul_eq_zero.mp val).resolve_left nt
    rw [map_sub] at zero
    exact gen p (sub_eq_zero.mp zero)
  rw [← norm,eq,norm]
  exact ew

theorem on_one {z} (i : I)
    (only : ∀ j, L j z = d j → ∀ w, L j w = d j → L i w = d i) :
    ∃ U : Set X, IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧
      ∀ w ∈ U, (∃ j, L j w = d j) → L i w = d i := by
  classical
  let U (j : I) := if L j z < d j then {w | L j w < d j}
    else if d j < L j z then {w | d j < L j w} else univ
  have op (j) : IsOpen (U j) := by
    unfold U
    split
    · exact isOpen_lt (linear_continuous _) continuous_const
    split
    · exact isOpen_lt continuous_const (linear_continuous _)
    · exact isOpen_univ
  have cv (j) : Convex ℝ (U j) := by
    unfold U
    split
    · exact convex_halfSpace_lt (L j).isLinear _
    split
    · exact convex_halfSpace_gt (L j).isLinear _
    · exact convex_univ
  refine ⟨⋂ j, U j,isOpen_iInter_of_finite op,convex_iInter cv,mem_iInter.mpr (fun j => ?_),?_⟩
  · unfold U
    split
    · exact (by assumption : L j z < d j)
    split
    · exact (by assumption : d j < L j z)
    · exact mem_univ _
  · rintro w hw ⟨j,eq⟩
    have m := mem_iInter.mp hw j
    apply only j _ w eq
    rcases lt_trichotomy (L j z) (d j) with lt|e|gt
    · unfold U at m
      rw [if_pos lt] at m
      exact ((show L j w < d j from m).ne eq).elim
    · exact e
    · unfold U at m
      rw [if_neg gt.not_lt,if_pos gt] at m
      exact ((show d j < L j w from m).ne' eq).elim

theorem determined (a : Domain K) (b : Domain D) (e : frontier K = frontier D)
    (nz : ∀ i, L i ≠ 0) (skin : ∀ w ∈ frontier K, ∃ i, L i w = d i) : K = D := by
  have empty : ¬ (gap K D).Nonempty := by
    intro ne
    obtain ⟨x,hx,g⟩ := (PlaneCut.generic_dense L d nz).exists_mem_open (gap_open a b) ne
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
    obtain ⟨i,hi⟩ := skin z (gap_frontier a b e hit)
    obtain ⟨U,op,cv,p,q⟩ := on_one L d i (good z hz i hi)
    exact no_wall a b e hit op cv p (nz i) (d i) (fun w hw f => q w hw (skin w f))
  have u : interior K ⊆ D := fun x hx => by_contra fun no => empty ⟨x,Or.inl ⟨hx,no⟩⟩
  have v : interior D ⊆ K := fun x hx => by_contra fun no => empty ⟨x,Or.inr ⟨hx,no⟩⟩
  exact Subset.antisymm (a.solid.symm.subset.trans (closure_minimal u b.compact.isClosed))
    (b.solid.symm.subset.trans (closure_minimal v a.compact.isClosed))

end Decode

theorem surface_unique {D : Set X} (a : Domain K) (b : Domain D)
    (s : Surface K B) (t : Surface D B) : K = D := by
  obtain ⟨_,Q,_⟩ := s.grid
  obtain ⟨P⟩ := CutGrid.make Q (fun _ => false)
  exact Decode.determined P.form P.offset a b
    (Set.ext fun x => (s.skin x).trans (t.skin x).symm) P.nz P.on_frontier

theorem Represents.unique_input {w : HexInput} {D : Set X} {A : Finset Tuple}
    (h : Represents w K B) (k : Represents w D A) : K = D ∧ B = A := by
  obtain rfl := h.unique k
  exact ⟨surface_unique h.1 k.1 h.2.1 k.2.1,rfl⟩
end PolyHex.Prescribed.Unnumbered
