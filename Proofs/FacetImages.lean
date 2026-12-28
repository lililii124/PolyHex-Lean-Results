import FacetChart
namespace PolyHex.Prescribed.Unnumbered.FacetChart
open Cubical Set CubeExample HexSupport
noncomputable section
open scoped Classical

theorem test_subcube {U : Set Corner} (h : Subcube U) (u : Corner) :
    u ∈ U ↔ ∀ f, (∀ v ∈ U, On f v) → On f u := by
  obtain ⟨D,prod⟩ := h
  refine ⟨fun hu f p => p _ hu,fun all => (prod u).mpr (fun i => ?_)⟩
  by_contra bad
  obtain ⟨f,a,b⟩ := side_index i (!(coords u i))
  have e := all f (by
    intro v hv
    rw [On,a,b]
    have ne : coords v i ≠ coords u i := fun e => bad (e ▸ (prod v).mp hv i)
    exact (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ ne)
  rw [On,a,b] at e
  cases g : coords u i <;> rw [g] at e <;> contradiction

theorem hull_test (c : HexCell) {U : Set Corner} (h : Subcube U) (x : X) :
    x ∈ c.cornerHull U ↔ x ∈ c.body ∧ ∀ f, (∀ v ∈ U, On f v) → x ∈ sideBody c.corner f := by
  obtain ⟨P⟩ := c.exists_planes
  let S := fun f => if ∀ v ∈ U, On f v then sideBody c.corner f else c.body
  have cv (f) : Convex ℝ (S f) := by
    unfold S
    split
    · exact side_convex _ _
    · exact c.convex
  have ex (f) : IsExtreme ℝ c.body (S f) := by
    unfold S
    split
    · rw [c.hull]
      exact P.side_extreme f
    · exact IsExtreme.refl _ _
  have test (u) : c.corner u ∈ ⋂ f, S f ↔ u ∈ U := by
    rw [mem_iInter,test_subcube h]
    constructor
    · intro all f hf
      apply (P.side_iff f u).mp
      simpa only [S,if_pos hf] using all f
    · intro a f
      unfold S
      split
      · exact (P.side_iff f u).mpr (a f (by assumption))
      · exact c.inside u
  have eq := c.face_generated (convex_iInter cv) (isExtreme_iInter ex)
  rw [show c.corner ⁻¹' (⋂ f, S f) = U from Set.ext test] at eq
  rw [eq]
  constructor
  · intro hx
    refine ⟨(isExtreme_iInter ex).1 hx,fun f hf => ?_⟩
    simpa only [S,if_pos hf] using mem_iInter.mp hx f
  · rintro ⟨hx,a⟩
    apply mem_iInter.mpr
    intro f
    unfold S
    split
    · exact a f (by assumption)
    · exact hx

variable {p : Corner → X} (P : Planes p)

def homeo : ↥(body p) ≃ₜ ↥cube :=
  letI : CompactSpace ↥(body p) := isCompact_iff_compactSpace.mp (finite_range p).isCompact_convexHull
  let f : ↥(body p) → ↥cube := fun x => ⟨coord P x.val,into P x.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (injective P x.property y.property (congrArg Subtype.val e))
    · intro z
      obtain ⟨x,h,e⟩ := onto P z.property
      exact ⟨⟨x,h⟩,Subtype.ext e⟩
  let e : ↥(body p) ≃ ↥cube := Equiv.ofBijective f bij
  have ce : Continuous e := (cont P).restrict.subtype_mk _
  ce.homeoOfEquivCompactToT2

def inverse (z : X) : X := if h : z ∈ cube then ((homeo P).symm ⟨z,h⟩).val else 0

theorem inv_eq {z} (hz : z ∈ cube) : inverse P z = ((homeo P).symm ⟨z,hz⟩).val :=
  dif_pos hz

theorem inv_mem {z} (hz : z ∈ cube) : inverse P z ∈ body p := by
  rw [inv_eq P hz]
  exact Subtype.property _

theorem left {x} (hx : x ∈ body p) : inverse P (coord P x) = x := by
  rw [inv_eq P (into P hx)]
  exact congrArg Subtype.val ((homeo P).symm_apply_apply ⟨x,hx⟩)

theorem right {z} (hz : z ∈ cube) : coord P (inverse P z) = z := by
  rw [inv_eq P hz]
  exact congrArg Subtype.val ((homeo P).apply_symm_apply ⟨z,hz⟩)

def tile : CurvedCell where
  map := inverse P
  cont := by
    apply continuousOn_iff_continuous_restrict.mpr
    have h : cube.restrict (inverse P) = fun z => ((homeo P).symm z).val :=
      funext fun z => inv_eq P z.property
    rw [h]
    exact continuous_subtype_val.comp (homeo P).symm.continuous
  inj := fun _ hx _ hy h =>
    (right P hx).symm.trans ((congrArg (coord P) h).trans (right P hy))

theorem region : (tile P).region = body p := by
  ext x
  exact ⟨fun ⟨_,h,e⟩ => e ▸ inv_mem P h,fun hx => ⟨_,into P hx,left P hx⟩⟩

theorem site : (tile P).site = p := by
  funext u
  change inverse P (corner u) = _
  rw [← vertex P,left P (mem_body _ _)]

theorem image_side (f) : (tile P).map '' side f = sideBody p f := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    apply (face P f (inv_mem P hz.1)).mp
    rw [right P hz.1]
    exact hz
  · intro hx
    have hit := (P.side_extreme f).1 hx
    exact ⟨_,(face P f hit).mpr hx,left P hit⟩

theorem image_face {U : Set Corner} (h : Subcube U) :
    (tile P).map '' cell.cornerHull U = P.cell.cornerHull U := by
  have sideEq (f) : sideBody cell.corner f = side f := quad_body f
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hz,all⟩ := (hull_test cell h z).mp hz
    refine (hull_test P.cell h _).mpr ⟨inv_mem P hz,fun f hf => ?_⟩
    change inverse P z ∈ sideBody p f
    rw [← image_side P]
    exact ⟨z,(sideEq f).subset (all f hf),rfl⟩
  · intro hx
    obtain ⟨hx,a⟩ := (hull_test P.cell h x).mp hx
    refine ⟨coord P x,(hull_test cell h _).mpr ⟨into P hx,fun f hf => ?_⟩,left P hx⟩
    rw [sideEq]
    exact (face P f hx).mpr (a f hf)

theorem image_arc (u v) (adj : Adj u v) :
    (tile P).arc u v = segment ℝ (p u) (p v) := by
  let U : Set Corner := {u,v}
  have hu : Subcube U := by
    apply subcube_iff_walk.mpr
    have flat : ∀ a b : Corner, Adj a b →
        first a b ∈ ({a,b} : Set Corner) ∧ second a b ∈ ({a,b} : Set Corner) := by
      simp only [mem_insert_iff,mem_singleton_iff]
      decide
    have back : Adj v u := (by decide : ∀ a b : Corner, Adj a b → Adj b a) _ _ adj
    rintro a b ha hb
    change a ∈ ({u,v} : Set Corner) at ha
    change b ∈ ({u,v} : Set Corner) at hb
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨Or.inl rfl,Or.inl rfl⟩
    · exact flat _ _ adj
    · rw [show U = _ from pair_comm _ _]
      exact flat _ _ back
    · exact ⟨Or.inr rfl,Or.inr rfl⟩
  have hull (c : HexCell) : c.cornerHull U = segment ℝ (c.corner u) (c.corner v) := by
    rw [HexCell.cornerHull,show U = {u,v} from rfl,image_pair,convexHull_pair]
  have eq := image_face P hu
  rw [hull,hull] at eq
  exact eq

end
end PolyHex.Prescribed.Unnumbered.FacetChart
