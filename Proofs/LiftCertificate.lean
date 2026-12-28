import AlmostCubical
import WarpedExample
namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

/-- The variables are one linear form and one intercept per volume cell.
    The finite inequalities use the original, fixed vertices of this mesh. -/
structure Coefficients (C : Finset (Set X)) where
  row : ↥C → X →ₗ[ℝ] ℝ
  constant : ↥C → ℝ

def Coefficients.eval (c : Coefficients C) (A : ↥C) (x : X) :=
  c.row A x + c.constant A

structure VertexSystem (B : Finset Tuple) (c : Coefficients C) : Prop where
  le : ∀ A D : ↥C, ∀ x ∈ D.val.extremePoints ℝ, c.eval A x ≤ c.eval D x
  lt : ∀ A D : ↥C, ∀ x ∈ D.val.extremePoints ℝ, x ∉ A.val → c.eval A x < c.eval D x
  zero : ∀ v ∈ B, ∀ j, ∀ A : ↥C, v j ∈ A.val → c.eval A (v j) = 0

theorem Coefficients.aff (c : Coefficients C) (A : ↥C) : Aff (c.eval A) := by
  refine ⟨(PlaneCut.linear_continuous _).add continuous_const,?_⟩
  intro x y a b sum
  simp only [eval,map_add,map_smul,smul_eq_mul]
  rw [show b = 1-a by linarith]
  ring

theorem affine_row {l : X → ℝ} (a : Aff l) :
    ∃ L : X →ₗ[ℝ] ℝ, ∃ b, ∀ x, l x = L x + b := by
  have hom (r : ℝ) (x : X) : l (r • x) - l 0 = r*(l x-l 0) := by
    have e := a.2 x 0 r (1-r) (by ring)
    rw [smul_zero,add_zero] at e
    rw [e]
    ring
  let L : X →ₗ[ℝ] ℝ :=
    { toFun := fun x => l x-l 0
      map_add' := by
        intro x y
        have e := a.2 x y (1/2) (1/2) (by norm_num)
        rw [← smul_add] at e
        change l (x+y) - l 0 = (l x - l 0) + (l y - l 0)
        linarith only [e,hom (1/2) (x+y)]
      map_smul' := hom }
  exact ⟨L,l 0,fun x => (sub_add_cancel _ _).symm⟩

theorem constraints_of_lift {h : X → ℝ} (m : Mesh K B C) (r : RegularLift K C h)
    (s : Surface K B) : ∃ c : Coefficients C, VertexSystem B c := by
  choose l a sup eq using fun A : ↥C => r.supports A.val A.property
  choose L b rep using fun A => affine_row (a A)
  let c : Coefficients C := ⟨L,b⟩
  have ev (A x) : l A x = c.eval A x := rep A x
  have inside (A : ↥C) := within m A.property
  have matchA (A : ↥C) (x) (hx : x ∈ A.val) : h x = l A x := ((eq A).symm.subset hx).2
  refine ⟨c,?_,?_,?_⟩
  · intro A D x hx
    rw [← ev,← ev,← matchA D x hx.1]
    exact sup A x (inside D hx.1)
  · intro A D x hx out
    rw [← ev,← ev,← matchA D x hx.1]
    have k := inside D hx.1
    exact lt_of_le_of_ne (sup A x k) (fun e => out ((eq A).subset ⟨k,e.symm⟩))
  · intro v hv j A hj
    rw [← ev,← matchA A _ hj]
    exact r.boundary _ ((s.skin _).mpr ⟨v,hv,subset_convexHull _ _ (mem_range_self _)⟩)

theorem lift_of_constraints (m : Mesh K B C) (d : Domain K) (s : Surface K B)
    (cv : Convex ℝ K) (c : Coefficients C) (p : VertexSystem B c) :
    ∃ h, RegularLift K C h := by
  classical
  have cell (D : ↥C) : ∃ v : HexCell, v.body = D.val :=
    (hexCell_iff_unitCube _).mpr ⟨m.compact _ D.property,m.convex _ D.property,m.cube _ D.property⟩
  have cmp (A D : ↥C) (x) (hx : x ∈ D.val) :
      c.eval A x ≤ c.eval D x ∧ (x ∉ A.val → c.eval A x < c.eval D x) := by
    obtain ⟨v,e⟩ := cell D
    rw [← e] at hx
    have h (u) : v.corner u ∈ D.val.extremePoints ℝ := by rw [← e]; exact v.extreme u
    have le (u) := p.le A D _ (h u)
    exact ⟨(from_vertices (c.aff A) (c.aff D) v le).1 x hx,
      strict_from_vertices (c.aff A) (c.aff D) v (m.convex _ A.property) le
        (fun u => p.lt A D _ (h u)) hx⟩
  have point {x : X} (hx : x ∈ K) : ∃ A : ↥C, x ∈ A.val := by
    obtain ⟨A,a,u⟩ := (m.cover x).mp hx
    exact ⟨⟨A,a⟩,u⟩
  obtain ⟨x,hx⟩ := d.connected.nonempty
  obtain ⟨A,_⟩ := point hx
  have ne : (Finset.univ : Finset ↥C).Nonempty := ⟨A,Finset.mem_univ _⟩
  let h := fun z => Finset.univ.sup' ne (fun D => c.eval D z)
  have major (D z) : c.eval D z ≤ h z :=
    Finset.le_sup' (fun G => c.eval G z) (Finset.mem_univ D)
  have hit (D : ↥C) (z) (hz : z ∈ D.val) : h z = c.eval D z :=
    le_antisymm (Finset.sup'_le ne _ (fun G _ => (cmp G D z hz).1)) (major _ _)
  have cont : ContinuousOn h K := by
    apply continuousOn_iff_isClosed.mpr
    intro T cl
    refine ⟨⋃ D : ↥C, c.eval D ⁻¹' T ∩ D.val,
      isClosed_iUnion_of_finite fun D => (cl.preimage (c.aff D).1).inter
        (m.compact _ D.property).isClosed,?_⟩
    ext z
    simp only [mem_inter_iff,mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨hz,k⟩
      obtain ⟨D,v⟩ := point k
      rw [hit D z v] at hz
      exact ⟨⟨D,hz,v⟩,k⟩
    · rintro ⟨⟨D,hz,v⟩,k⟩
      rw [hit D z v]
      exact ⟨hz,k⟩
  refine ⟨h,cont,⟨cv,?_⟩,?_,?_⟩
  · intro u _ v _ a b ha hb ab
    apply Finset.sup'_le ne
    intro D _
    rw [(c.aff D).2 _ _ _ _ ab]
    exact add_le_add (mul_le_mul_of_nonneg_left (major _ _) ha)
      (mul_le_mul_of_nonneg_left (major _ _) hb)
  · intro z hz
    obtain ⟨v,hv,zv⟩ := (s.skin z).mp hz
    obtain ⟨⟨D,g,f⟩,_⟩ := (m.skin (body v)).mpr ⟨v,hv,rfl⟩
    let J : ↥C := ⟨D,g⟩
    have sub : body v ⊆ J.val := f.1.2.2.2.1
    rw [hit J _ (sub zv)]
    have zero : body v ⊆ {w | c.eval J w = 0} := by
      apply convexHull_min
      · rintro _ ⟨j,rfl⟩
        exact p.zero _ hv j J (sub (subset_convexHull _ _ (mem_range_self _)))
      intro u hu w hw a b _ _ ab
      change c.eval J _ = 0
      rw [(c.aff J).2 _ _ _ _ ab,show c.eval J u = 0 from hu,show c.eval J w = 0 from hw]
      simp
    exact zero zv
  · intro U hu
    let J : ↥C := ⟨U,hu⟩
    refine ⟨_,c.aff J,fun z _ => major J z,?_⟩
    ext z
    refine ⟨fun m' => ?_,fun g => ⟨within m hu g,hit J z g⟩⟩
    obtain ⟨D,v⟩ := point m'.1
    exact by_contra fun out => (cmp J D z v).2 out |>.ne ((m'.2).symm.trans (hit D _ v))

theorem vertex_iff (m : Mesh K B C) (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) :
    (∃ h, RegularLift K C h) ↔ ∃ c : Coefficients C, VertexSystem B c :=
  ⟨fun ⟨_,r⟩ => constraints_of_lift m r s,fun ⟨c,h⟩ => lift_of_constraints m d s cv c h⟩

theorem warped_system :
    ∃ C, Mesh Warp.solid Warp.skin C ∧ C.card ≤ 7711360 ∧ RationalMesh C ∧
      ((∃ h, RegularLift Warp.solid C h) ↔ ∃ c : Coefficients C, VertexSystem Warp.skin c) := by
  obtain ⟨C,m,b,r⟩ := Warp.example_mesh
  exact ⟨C,m,b,r,vertex_iff m Warp.domain Warp.surface Warp.cv⟩
end PolyHex.Prescribed.Unnumbered.Lift
