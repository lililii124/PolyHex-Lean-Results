import SchlegelLift
import ConvexDomain
import MirrorBandGrid
import SphereCubification
namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h l : X → ℝ}

theorem zero_aff : Aff (fun _ => 0) := ⟨continuous_const,fun x y a b _ => by simp⟩

theorem from_vertices {g : X → ℝ} (hg : Aff g) (hl : Aff l) (c : HexCell)
    (le : ∀ u, g (c.corner u) ≤ l (c.corner u)) :
    (∀ x ∈ c.body, g x ≤ l x) ∧ equalizer c.body l g =
    convexHull ℝ (range c.corner ∩ {x | l x = g x}) := by
  have all : c.body ⊆ {x | g x ≤ l x} := by
    rw [c.hull]
    apply convexHull_min
    · rintro _ ⟨u,rfl⟩
      exact le u
    · intro x hx y hy a b ha hb sum
      change g _ ≤ l _
      rw [hg.2 _ _ _ _ sum,hl.2 _ _ _ _ sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have cv : Convex ℝ (equalizer c.body l g) := by
    intro x hx y hy a b ha hb sum
    refine ⟨c.convex hx.1 hy.1 ha hb sum,?_⟩
    rw [hl.2 _ _ _ _ sum,hg.2 _ _ _ _ sum,hx.2,hy.2]
  have ex : IsExtreme ℝ c.body (equalizer c.body l g) := by
    refine ⟨fun _ e => e.1,?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,sum,rfl⟩
    have eq := hz.2
    rw [hl.2 _ _ _ _ sum,hg.2 _ _ _ _ sum] at eq
    have p := mul_le_mul_of_nonneg_left (show g x ≤ l x from all hx) ha.le
    have q := mul_le_mul_of_nonneg_left (show g y ≤ l y from all hy) hb.le
    exact ⟨⟨hx,mul_left_cancel₀ ha.ne' (by linarith only [eq,p,q])⟩,
      ⟨hy,mul_left_cancel₀ hb.ne' (by linarith only [eq,p,q])⟩⟩
  refine ⟨fun _ hx => all hx,?_⟩
  have ext : IsExtreme ℝ (convexHull ℝ (range c.corner)) (equalizer c.body l g) :=
    by rw [← c.hull]; exact ex
  rw [PyramidFaces.generated_by_vertices cv ext]
  apply congrArg (convexHull ℝ)
  ext x
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a =>
    ⟨a.1,by rw [c.hull]; exact subset_convexHull ℝ _ a.1,a.2⟩⟩

theorem strict_from_vertices {g : X → ℝ} (hg : Aff g) (hl : Aff l) (c : HexCell)
    {S : Set X} (cv : Convex ℝ S) (le : ∀ u, g (c.corner u) ≤ l (c.corner u))
    (strict : ∀ u, c.corner u ∉ S → g (c.corner u) < l (c.corner u))
    {x} (hx : x ∈ c.body) (out : x ∉ S) : g x < l x := by
  obtain ⟨all,e⟩ := from_vertices hg hl c le
  refine lt_of_le_of_ne (all _ hx) (fun eq => out ?_)
  have hit : x ∈ equalizer c.body l g := ⟨hx,eq.symm⟩
  rw [e] at hit
  refine convexHull_min ?_ cv hit
  rintro _ ⟨⟨u,rfl⟩,a⟩
  exact by_contra (fun no => (strict u no).ne' a)

theorem single_mesh (P : HexCell) (_s : Surface P.body B) (real : TrueFacets P.body B) :
    ∃ C, Mesh P.body B C ∧ RegularLift P.body C (fun _ => 0) := by
  classical
  refine ⟨{P.body},?_,continuous_const.continuousOn,⟨P.convex,?_⟩,fun _ _ => rfl,?_⟩
  · have data := (hexCell_iff_unitCube _).mp ⟨P,rfl⟩
    constructor
    · simpa only [Finset.mem_singleton,forall_eq] using data.1
    · simpa only [Finset.mem_singleton,forall_eq] using data.2.1
    · simpa only [Finset.mem_singleton,forall_eq] using data.2.2
    · intro x
      simp
    · intro A a D b
      rw [Finset.mem_singleton] at a b
      rw [a,b,inter_self]
    · intro S
      rw [← real]
      simp only [Finset.mem_singleton,exists_eq_left]
      refine and_iff_left_of_imp (fun f x hx => ?_)
      exact ⟨subset_closure (f.1.2.2.2.1 hx),fun hit =>
        f.1.2.1 (FacetGeometry.extreme_interior f.1.2.2.2 hit hx)⟩
  · intro x _ y _ a b _ _ _
    simp
  · intro A a
    rw [Finset.mem_singleton] at a
    exact ⟨_,zero_aff,fun _ _ => le_rfl,by rw [a]; ext; simp [equalizer]⟩

theorem six_input {p : Corner → X} (P : HexSupport.Planes p) :
    ∃ B, Admissible P.cell.body B ∧ B.card = 6 ∧
      ∃ C, Mesh P.cell.body B C ∧ RegularLift P.cell.body C (fun _ => 0) := by
  obtain ⟨B,L⟩ := lists_exist (MirrorBand.boundaryGrid P)
  have real : TrueFacets P.cell.body B := by
    intro S
    rw [L.match_face,P.cell.facet_iff]
    exact exists_congr fun _ => eq_comm
  have d := convex_domain (K:=P.cell.body) (finite_range _).isCompact_convexHull P.cell.convex P.full
  exact ⟨B,⟨d,L.surface,P.cell.convex,by rw [L.card],real⟩,L.card,single_mesh P.cell L.surface real⟩

theorem ordinary (a : Admissible K B) : ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card := by
  obtain ⟨d,s,cv,e,_⟩ := a
  obtain ⟨C,m,b,_⟩ := kernel_even_bound d s (convex_kernel d cv) e
  exact ⟨C,m,b⟩

end PolyHex.Prescribed.Unnumbered.Lift
