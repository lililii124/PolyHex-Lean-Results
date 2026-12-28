import QualityAngle
import ConvexDomain
import SphereCubification
import MirrorBandGrid
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace SJ
open CubeExample (corner coords val axis high)
open HexSupport (Planes On)
noncomputable section

def skew (t : ℝ) (u : Corner) : X :=
  ![corner u 0 + corner u 1,t * corner u 1,corner u 2]

def undo (t : ℝ) : Fin 3 → (X →ₗ[ℝ] ℝ) :=
  ![LinearMap.proj 0 - t⁻¹ • LinearMap.proj 1,t⁻¹ • LinearMap.proj 1,LinearMap.proj 2]

theorem recovered {t : ℝ} (ht : 0 < t) (i) (u) : undo t i (skew t u) = corner u i := by
  fin_cases i <;> simp [undo,skew,inv_mul_cancel_left₀ ht.ne']

def planes {t : ℝ} (ht : 0 < t) : Planes (skew t) where
  cut f := if high f then -(undo t (axis f)) else undo t (axis f)
  rhs f := if high f then -1 else 0
  eq f u h := by
    change coords u (axis f) = high f at h
    cases g : high f <;> simp [recovered ht,corner,h,g,val]
  pos f u h := by
    unfold On at h
    cases g : high f <;> cases e : coords u (axis f) <;>
      simp [recovered ht,corner,g,e,val] at *

theorem bad_cell {A : Set X} (c : HexCell) (eq : c.body = A)
    {t : ℝ} (ht : 0 < t) (face : Facet A ((planes ht).quad 4).body) :
    ∃ x ∈ CubeExample.cube, scaled c.corner x ≤ t := by
  rw [← eq] at face
  let g := (planes ht).quad 4
  have u : g.v 1 - g.v 0 = horizontal := by
    change skew t (true,false,false) - skew t (false,false,false) = _
    funext j
    fin_cases j <;> simp [skew,corner,coords,val,horizontal]
  have v : g.v 3 - g.v 0 = slope t := by
    change skew t (false,true,false) - skew t (false,false,false) = _
    funext j
    fin_cases j <;> simp [skew,corner,coords,val,slope]
  have x : Occurs c (g.v 0) (g.v 1) := (Cubical.edge_iff _ _ _).mpr
    ⟨g.inj.ne (by decide),face.1.2.2.2.trans (g.sides 0)⟩
  have y : Occurs c (g.v 0) (g.v 3) := by
    apply (Cubical.edge_iff _ _ _).mpr
    refine ⟨g.inj.ne (by decide),?_⟩
    rw [segment_symm]
    exact face.1.2.2.2.trans (g.sides 3)
  obtain ⟨a,b,ab,ha,hb⟩ := x
  obtain ⟨a',d,ad,ha',hd⟩ := y
  have same := c.injective (ha'.trans ha.symm)
  subst a'
  exact ⟨_,CubeExample.corner_mem a,bad_angle ht c.corner a b d ab ad
    (by rw [ha,hb,u]) (by rw [ha,hd,v])⟩

theorem sharp_example {t : ℝ} (ht : 0 < t) :
    ∃ K B, Domain K ∧ Surface K B ∧ Convex ℝ K ∧ SimplyConnectedSpace ↥K ∧
      B.card = 6 ∧ (∃ C, Mesh K B C) ∧ ∀ C, Mesh K B C →
      ∃ A ∈ C, ∀ c : HexCell, c.body = A → ∃ x ∈ CubeExample.cube, scaled c.corner x ≤ t := by
  let P := planes ht
  let Q := MirrorBand.boundaryGrid P
  obtain ⟨B,L⟩ := lists_exist Q
  have cv := P.cell.convex
  have d := convex_domain (K:=P.cell.body) (finite_range _).isCompact_convexHull cv P.full
  letI : ContractibleSpace ↥P.cell.body := cv.contractibleSpace d.connected.nonempty
  obtain ⟨C,m,_⟩ := convex40_uniform d L.surface cv (by rw [L.card]) (by rw [L.card]; decide)
  refine ⟨_,B,d,L.surface,cv,inferInstance,L.card,⟨C,m⟩,?_⟩
  intro D n
  obtain ⟨⟨A,a,f⟩,_⟩ := (n.skin (Q.quad 4).body).mpr ⟨_,L.all 4,rfl⟩
  exact ⟨A,a,fun c h => bad_cell c h ht f⟩

end
end SJ

theorem no_uniform_sj (ε : ℝ) (pos : 0 < ε) :
    ∃ K B, Domain K ∧ Surface K B ∧ Convex ℝ K ∧ SimplyConnectedSpace ↥K ∧
      B.card = 6 ∧ (∃ C, Mesh K B C) ∧ ∀ C, Mesh K B C →
      ∃ A ∈ C, ∀ c : HexCell, c.body = A → ∃ x ∈ CubeExample.cube, SJ.scaled c.corner x < ε := by
  obtain ⟨K,B,d,s,cv,sc,card,existsM,all⟩ := SJ.sharp_example (half_pos pos)
  refine ⟨K,B,d,s,cv,sc,card,existsM,fun C h => ?_⟩
  obtain ⟨A,a,k⟩ := all C h
  refine ⟨A,a,fun c e => ?_⟩
  obtain ⟨x,hx,b⟩ := k c e
  exact ⟨x,hx,b.trans_lt (half_lt_self pos)⟩

theorem no_quality_constant :
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ K B, Domain K → Surface K B → Convex ℝ K →
      SimplyConnectedSpace ↥K → B.card = 6 → (∃ C, Mesh K B C) →
      ∃ C, Mesh K B C ∧ SJ.Good C r := by
  rintro ⟨r,pos,h⟩
  obtain ⟨K,B,d,s,cv,sc,card,existsM,bad⟩ := no_uniform_sj r pos
  obtain ⟨C,m,q⟩ := h K B d s cv sc card existsM
  obtain ⟨A,a,k⟩ := bad C m
  obtain ⟨c,e,_,g⟩ := q A a
  obtain ⟨x,hx,b⟩ := k c e
  exact (not_lt_of_ge (g x hx)) b
end PolyHex.Prescribed.Unnumbered
