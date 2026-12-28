import Zonotope
import ActualPanels

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {K : Set X} {B : Finset Tuple} {P : Form}

def peak (P : Form) (K : Set X) := {x ∈ K | ∀ y ∈ K, P y ≤ P x}

theorem exposed (P : Form) (K : Set X) : IsExposed ℝ K (peak P K) :=
  fun _ => ⟨⟨P,P.continuous_of_finiteDimensional⟩,rfl⟩

theorem reaches (P : Form) (c : IsCompact K) (m : K.Nonempty) : (peak P K).Nonempty := by
  obtain ⟨x,h,k⟩ := c.exists_isMaxOn m P.continuous_of_finiteDimensional.continuousOn
  exact ⟨x,h,fun _ a => k a⟩

theorem not_flat (d : Domain K) (nz : P ≠ 0) : peak P K ≠ K := by
  intro h
  obtain ⟨x,hx⟩ := interior_point d
  have eq (y) (m : y ∈ K) : P y = P x :=
    le_antisymm ((show x ∈ peak P K from h.symm.subset (interior_subset hx)).2 y m)
      ((show y ∈ peak P K from h.symm.subset m).2 x (interior_subset hx))
  apply nz
  apply LinearMap.ext
  intro v
  obtain ⟨_,k,a,b,_,hb,r,rfl⟩ := FacetGeometry.near_point isOpen_interior hx (x+v)
  have e := eq _ (interior_subset k)
  rw [map_add,map_smul,map_smul,map_add,smul_eq_mul,smul_eq_mul] at e
  change P v = 0
  exact (mul_eq_zero.mp (show b * P v = 0 by linarith only [e,congrArg (· * P x) r])).resolve_left hb.ne'

theorem in_panel (a : Admissible K B) (nz : P ≠ 0) :
    ∃ q : Quad, q.v ∈ B ∧ peak P K ⊆ q.body ∧ q.body ⊆ K := by
  let S := peak P K
  have e : IsExtreme ℝ K S := (exposed P K).isExtreme
  have c : Convex ℝ S := (exposed P K).convex a.2.2.1
  have p := not_flat a.1 nz
  have pos : Proper4 (top K) (top S) := by
    refine ⟨(reaches P a.1.compact a.1.connected.nonempty).image _,?_,graph_face zero_aff c e⟩
    intro h
    exact p (Subset.antisymm e.1 (fun x hx =>
      (View.base_mem x).mp (h.symm.subset ((View.base_mem x).mpr hx))))
  obtain ⟨_,G,l⟩ := a.2.1.grid
  have ex (i) : IsExtreme ℝ K (G.quad i).body :=
    ((a.2.2.2.2 _).mpr ⟨_,l.all i,rfl⟩).1.2.2.2
  have cover : ∀ z ∈ top S, ∃ i, z ∈ top (G.quad i).body := by
    rintro _ ⟨x,m,rfl⟩
    have f : x ∈ frontier K :=
      ⟨subset_closure (e.1 m),fun h => p (FacetGeometry.extreme_interior e h m)⟩
    obtain ⟨i,g⟩ := (G.skin x).mp f
    exact ⟨i,x,g,rfl⟩
  obtain ⟨i,k⟩ := finite_faces pos (fun i => top (G.quad i).body)
    (fun i => (graph_face zero_aff (G.quad i).convex (ex i)).2) cover
  exact ⟨G.quad i,l.all i,fun x hx => (View.base_mem x).mp (k ((View.base_mem x).mpr hx)),(ex i).1⟩

theorem four_points (a : Admissible K B) (nz : P ≠ 0) :
    ∃ v : Fin 4 → X, (∀ i, v i ∈ K) ∧ ∀ M : Form, ∃ i, v i ∈ peak M (peak P K) := by
  obtain ⟨q,_,r,s⟩ := in_panel a nz
  refine ⟨q.v,fun i => s (q.corners i).1,fun M => ?_⟩
  have c := (exposed P K).isCompact a.1.compact
  have m := reaches P a.1.compact a.1.connected.nonempty
  have e := (exposed M (peak P K)).isExtreme
  obtain ⟨x,h⟩ := ((exposed M _).isCompact c).extremePoints_nonempty (reaches M c m)
  have u := (exposed P K).isExtreme.mono s r
  obtain ⟨i,rfl⟩ := extremePoints_convexHull_subset
    (u.extremePoints_subset_extremePoints (e.extremePoints_subset_extremePoints h))
  exact ⟨i,h.1⟩

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
