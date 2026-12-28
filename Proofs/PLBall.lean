import EmbeddedSphere
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace PL
open CubeExample (cube)

theorem image_domain (d : Domain K) (e : X ≃ₜ X) : Domain (e '' K) := by
  refine ⟨d.compact.image e.continuous,d.connected.image _ e.continuous.continuousOn,?_,?_⟩
  · rw [← e.image_interior,← e.image_closure,d.solid]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,V,o,p,m,⟨a⟩⟩ := d.manifold x hx
    refine ⟨e '' U,V,e.isOpenMap U o,p,mem_image_of_mem e m,⟨Homeomorph.trans ?_ a⟩⟩
    apply Homeomorph.subtype e.symm
    intro y
    rw [mem_inter_iff,mem_inter_iff]
    have iff (S : Set X) : y ∈ e '' S ↔ e.symm y ∈ S := by
      exact ⟨fun ⟨z,hz,u⟩ => by rw [← u,e.symm_apply_apply]; exact hz,
        fun a => ⟨_,a,e.apply_symm_apply _⟩⟩
    exact and_congr (iff U) (iff K)

theorem from_extension (s : Sphere B) (ex : Extension B) (even : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ Ball K ∧ ∃ C, Mesh K B C := by
  obtain ⟨e,h,a,b⟩ := ex
  have d := image_domain CubeExample.domain e
  have skin : Surface (e '' cube) B := by
    refine ⟨s.strict,s.meet,s.twice,fun x => ?_⟩
    rw [← e.image_frontier,h]
    rfl
  have ball : Ball (e '' cube) := by
    refine ⟨e,e.symm,e.continuous.continuousOn,e.symm.continuous.continuousOn,
      fun x hx => mem_image_of_mem e hx,?_,⟨fun x _ => e.symm_apply_apply x,
      fun x _ => e.apply_symm_apply x⟩,a,b⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [e.symm_apply_apply]
    exact hx
  have home : ↥(frontier cube) ≃ₜ ↥(frontier (e '' cube)) := by
    apply Homeomorph.subtype e
    intro x
    rw [← e.image_frontier,e.injective.mem_set_image]
  obtain ⟨r⟩ := Radial.kernel_sphere CubeExample.domain
    (convex_kernel CubeExample.domain CubeExample.cube_convex)
  exact ⟨_,d,skin,ball,sphere_surface_fill d skin ⟨home.symm.trans r⟩ even⟩

theorem reduce_schoenflies (h : SchoenfliesTarget) : EmbeddedTarget :=
  fun B s => from_extension s (h B s)

theorem cube_affine : FiniteAffine cube id := by
  refine ⟨{cube},finite_singleton _,by simp,?_⟩
  intro A ha
  obtain rfl := mem_singleton_iff.mp ha
  exact ⟨⟨_,finite_range _,CubeExample.cell.hull⟩,AffineMap.id ℝ X,fun _ _ => rfl⟩

theorem skin_affine (s : Surface K B) : FiniteAffine (frontier K) id := by
  refine ⟨body '' (↑B : Set Tuple),B.finite_toSet.image _,fun x => ?_,?_⟩
  · rw [s.skin]
    constructor
    · rintro ⟨v,hv,a⟩
      exact ⟨_,⟨v,hv,rfl⟩,a⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,a⟩
      exact ⟨v,hv,a⟩
  · rintro A ⟨v,_,rfl⟩
    exact ⟨⟨_,finite_range v,rfl⟩,AffineMap.id ℝ X,fun _ _ => rfl⟩

theorem cube_sphere : ∃ B, Sphere B ∧ B.card = 6 ∧ Extension B := by
  obtain ⟨B,⟨s,_,_⟩,_,card⟩ := cube40_example
  have eq : carrier B = frontier cube := Set.ext fun x => (s.skin x).symm
  refine ⟨B,⟨s.strict,s.meet,s.twice,?_⟩,card,Homeomorph.refl X,?_⟩
  · rw [eq]
    exact ⟨id,id,continuousOn_id,continuousOn_id,mapsTo_id _,mapsTo_id _,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,skin_affine s,skin_affine s⟩
  · change id '' frontier cube = carrier B ∧ FiniteAffine cube id ∧ FiniteAffine (id '' cube) id
    rw [eq,image_id,image_id]
    exact ⟨rfl,cube_affine,cube_affine⟩

namespace Star
open Cone (ray cone)
noncomputable section
variable {S T A : Set X} {z w x y : X}

/-- A condition on the specified surface alone, with no solid or mesh supplied. -/
structure RadialSkin (S : Set X) (z : X) : Prop where
  off : z ∉ S
  exit : ∀ d : X, d ≠ 0 → ∃! t : ℝ, 0 < t ∧ ray z d t ∈ S

theorem of_kernel (d : Domain K) (k : HasKernel K) :
    ∃ z, RadialSkin (frontier K) z ∧ cone z (frontier K) = K := by
  obtain ⟨_,_,⟨z,h⟩,sub,vis⟩ := k
  have c := d.compact.isClosed
  have b := d.compact.isBounded
  exact ⟨z,⟨fun e => e.2 (Cone.center_interior (sub h) (vis z h)),
    fun _ => Cone.unique_exit c b (sub h) (vis z h)⟩,Cone.cone_frontier c b (sub h) (vis z h)⟩

theorem RadialSkin.base (s : RadialSkin S z) :
    S.Nonempty := by
  have ne : (1:X) ≠ 0 := one_ne_zero
  obtain ⟨_,⟨_,a⟩,_⟩ := s.exit _ ne
  exact ⟨_,a⟩

theorem RadialSkin.span (s : RadialSkin S z) (cv : Convex ℝ A) (sub : A ⊆ S) :
    z ∉ affineSpan ℝ A := by
  intro hit
  have h : z ∈ affineSpan ℝ (range (Subtype.val : A → X)) := by rwa [Subtype.range_coe]
  obtain ⟨y,hy,r,hr,mem⟩ := ConeSimplex.span_witness h
  rw [Subtype.range_coe,cv.convexHull_eq] at hy mem
  have nz : y-z ≠ 0 := sub_ne_zero.mpr (show y ≠ z from fun e => s.off (e ▸ sub hy))
  have a : ray z (y-z) 1 ∈ S := by rw [Cone.ray,one_smul,add_sub_cancel]; exact sub hy
  have b : ray z (y-z) r ∈ S := by rw [Cone.ray_eq]; exact sub mem
  exact hr.2.ne ((s.exit _ nz).unique ⟨hr.1,b⟩ ⟨one_pos,a⟩)

theorem RadialSkin.height (s : RadialSkin S z) (cv : Convex ℝ A) (sub : A ⊆ S) :
    ∃ L : X →ₗ[ℝ] ℝ, ∀ y ∈ A, L (y-z) = 1 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · exact ⟨0,fun _ h => h.elim⟩
  let D := (affineSpan ℝ A).direction
  have iu := subset_affineSpan ℝ A hu
  have no : z-u ∉ D := by
    intro h
    have a : (z-u) + u ∈ affineSpan ℝ A :=
      AffineSubspace.vadd_mem_of_mem_direction h iu
    rw [sub_add_cancel] at a
    exact s.span cv sub a
  let b := Basis.ofVectorSpace ℝ (X ⧸ D)
  have some : ∃ i, b.coord i (D.mkQ (z-u)) ≠ 0 := by
    by_contra! all
    have el : b.repr (D.mkQ (z-u)) = 0 := by
      ext i
      exact all i
    apply no
    exact (Submodule.Quotient.mk_eq_zero _).mp (b.repr.injective (el.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ := some
  let L := (b.coord i).comp D.mkQ
  have nz : L (z-u) ≠ 0 := hi
  refine ⟨(-L (z-u))⁻¹ • L,fun v hv => ?_⟩
  have zv : L (v-u) = 0 := by
    have m : v-u ∈ D := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A hv) iu
    change b.coord i (D.mkQ (v-u)) = 0
    rw [show D.mkQ (v-u) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr m,map_zero]
  rw [LinearMap.smul_apply,smul_eq_mul,show v-z = (v-u)-(z-u) by abel,map_sub L (v-u) (z-u),zv,zero_sub,
    inv_mul_cancel₀ (neg_ne_zero.mpr nz)]

theorem RadialSkin.repr (s : RadialSkin S z) (x : X) :
    ∃ y ∈ S, ∃ t : ℝ, 0 ≤ t ∧ ray z (y-z) t = x := by
  by_cases a : x = z
  · obtain ⟨y,hy⟩ := s.base
    exact ⟨y,hy,0,le_rfl,by simp [Cone.ray,a]⟩
  obtain ⟨t,⟨pt,ht⟩,_⟩ := s.exit (x-z) (sub_ne_zero.mpr a)
  refine ⟨_,ht,t⁻¹,(inv_pos.mpr pt).le,?_⟩
  rw [Cone.ray,Cone.ray,add_sub_cancel_left,inv_smul_smul₀ pt.ne',add_sub_cancel]

theorem RadialSkin.extend (s : RadialSkin S z) (f : X → X) (w : X) :
    ∃ F : X → X, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → F (ray z (y-z) t) = ray w (f y-w) t := by
  choose a ha b hb h using s.repr
  refine ⟨fun x => ray w (f (a x)-w) (b x), fun y hy t pt => ?_⟩
  let u := ray z (y-z) t
  have inverse (v : X) (q : ℝ) (pq : 0 < q) (e : ray z (v-z) q = u) :
      ray z (u-z) q⁻¹ = v := by
    rw [← e,Cone.ray,Cone.ray,add_sub_cancel_left,inv_smul_smul₀ pq.ne',add_sub_cancel]
  have zero (v : X) (hv : v ∈ S) (q : ℝ) (e : ray z (v-z) q = u) : u = z ↔ q = 0 := by
    rw [← e,Cone.ray]
    constructor
    · intro eq
      have h0 := add_left_cancel (eq.trans (add_zero z).symm)
      exact (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (show v ≠ z from fun e => s.off (e ▸ hv)))
    · intro eq
      rw [eq,zero_smul,add_zero]
  change ray w (f (a u)-w) (b u) = ray w (f y-w) t
  have first := zero (a u) (ha u) (b u) (h u)
  have last := zero y hy t rfl
  by_cases uz : u = z
  · rw [first.mp uz,last.mp uz]
    simp [Cone.ray]
  have pu := lt_of_le_of_ne (hb u) (Ne.symm (mt first.mpr uz))
  have py := lt_of_le_of_ne pt (Ne.symm (mt last.mpr uz))
  have au := inverse (a u) _ pu (h u)
  have ay := inverse y _ py rfl
  have eq : (b u)⁻¹ = t⁻¹ := (s.exit _ (sub_ne_zero.mpr uz)).unique
    ⟨inv_pos.mpr pu,au.symm ▸ ha u⟩ ⟨inv_pos.mpr py,ay.symm ▸ hy⟩
  rw [eq,ay] at au
  rw [← au,inv_injective eq]

variable {F f : X → X}
def Along (S : Set X) (z w : X) (f F : X → X) :=
  ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → F (ray z (y-z) t) = ray w (f y-w) t

theorem Along.apex (h : Along S z w f F) (s : RadialSkin S z) : F z = w := by
  obtain ⟨y,hy⟩ := s.base
  simpa [Cone.ray] using h y hy 0 le_rfl

theorem Along.old (h : Along S z w f F) (hy : y ∈ S) : F y = f y := by
  simpa only [Cone.ray,one_smul,add_sub_cancel] using h y hy 1 zero_le_one

def spread (z : X) (A : Set X) : Set X :=
  {x | ∃ y ∈ A, ∃ t : ℝ, 0 ≤ t ∧ ray z (y-z) t = x}

theorem closed_spread (s : RadialSkin S z) (cv : Convex ℝ A) (sub : A ⊆ S)
    (cp : IsCompact A) : IsClosed (spread z A) := by
  obtain ⟨L,hL⟩ := s.height cv sub
  letI : CompactSpace A := isCompact_iff_compactSpace.mp cp
  let r := fun p : X × A => L (p.1 - z)
  let H := {p : X × A | 0 ≤ r p ∧ ray z (p.2.val-z) (r p) = p.1}
  have c : Continuous r := L.continuous_of_finiteDimensional.comp
    (continuous_fst.sub continuous_const)
  have e : Continuous (fun p : X × A => ray z (p.2.val-z) (r p)) :=
    continuous_const.add (c.smul ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  have cl : IsClosed H := (isClosed_le continuous_const c).inter (isClosed_eq e continuous_fst)
  have eq : spread z A = Prod.fst '' H := by
    ext u
    constructor
    · rintro ⟨y,hy,t,pt,rfl⟩
      refine ⟨(_,⟨y,hy⟩),?_,rfl⟩
      have h : r (ray z (y-z) t,⟨y,hy⟩) = t := by
        change L (z + t • (y-z) - z) = t
        rw [add_sub_cancel_left,map_smul,hL _ hy,smul_eq_mul,mul_one]
      exact ⟨h.symm ▸ pt,congrArg (ray z (y-z)) h⟩
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      exact ⟨y.val,y.property,_,h.1,h.2⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace H cl

theorem Along.linear_piece (h : Along S z w f F) (s : RadialSkin S z)
    (cv : Convex ℝ A) (sub : A ⊆ S) (l : X →ᵃ[ℝ] X) (e : EqOn f l A) :
    ∃ H : X →ᵃ[ℝ] X, (∀ x, F x = H x ∨ x ∉ insert z (spread z A)) ∧ Continuous H := by
  obtain ⟨L,hL⟩ := s.height cv sub
  let D := l.linear + L.smulRight (l z - w)
  let H : X →ᵃ[ℝ] X := ⟨fun x => w + D (x-z),D,by
    intro p v
    change w + D (v+p-z) = D v + (w+D (p-z))
    rw [add_sub_assoc,map_add,add_left_comm]⟩
  refine ⟨H,fun x => or_iff_not_imp_right.mpr fun no => ?_,continuous_const.add
    (D.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))⟩
  rcases not_not.mp no with join|⟨y,hy,t,pt,rfl⟩
  · subst x
    change F z = w + D (z-z)
    rw [h.apex s,sub_self,map_zero,add_zero]
  · have d : D (y-z) = f y - w := by
      have q : l.linear (y-z) = l y - l z := l.linearMap_vsub y z
      change l.linear (y-z) + L (y-z) • (l z - w) = f y - w
      rw [q,hL y hy,one_smul,e hy]
      abel
    change F (ray z (y-z) t) = w + D (z+t • (y-z)-z)
    rw [h y (sub hy) t pt,add_sub_cancel_left,map_smul,d]
    rfl

theorem Along.cont (h : Along S z w f F) (s : RadialSkin S z)
    (pieces : FiniteAffine S f) : Continuous F := by
  classical
  obtain ⟨I,fi,cover,p⟩ := pieces
  letI := fi.fintype
  rw [continuous_iff_isClosed]
  intro D cl
  have eq : F ⁻¹' D = ⋃ A : I, spread z A.val ∩ F ⁻¹' D := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨y,hy,t,pt,r⟩ := s.repr x
      obtain ⟨A,m,a⟩ := (cover y).mp hy
      exact ⟨⟨A,m⟩,⟨y,a,t,pt,r⟩,hx⟩
    · exact fun ⟨_,b⟩ => b.2
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro A
  obtain ⟨⟨V,fin,eq⟩,l,e⟩ := p _ A.property
  have sub : A.val ⊆ S := fun x hx => (cover x).mpr ⟨_,A.property,hx⟩
  have cv : Convex ℝ A.val := eq.symm ▸ convex_convexHull ℝ V
  have cp : IsCompact A.val := eq.symm ▸ fin.isCompact_convexHull
  obtain ⟨H,line,c⟩ := h.linear_piece s cv sub l e
  have diff : spread z A.val ∩ F ⁻¹' D = spread z A.val ∩ H ⁻¹' D := by
    ext x
    refine and_congr_right fun hx => ?_
    simp only [mem_preimage,(line x).resolve_right (not_not.mpr (Or.inr hx))]
  rw [diff]
  exact (closed_spread s cv sub cp).inter (cl.preimage c)


theorem Along.pieces (h : Along S z w f F) (s : RadialSkin S z)
    (pieces : FiniteAffine S f) : FiniteAffine (cone z S) F := by
  obtain ⟨I,fi,cover,p⟩ := pieces
  refine ⟨cone z '' I,fi.image _,fun x => ⟨?_,?_⟩,?_⟩
  · intro member
    rcases mem_insert_iff.mp member with rfl|hit
    · obtain ⟨y,hy⟩ := s.base
      obtain ⟨A,m,_⟩ := (cover y).mp hy
      exact ⟨_,mem_image_of_mem (cone x) m,Cone.apex _ _⟩
    obtain ⟨y,hy,eq⟩ := mem_iUnion₂.mp hit
    obtain ⟨A,m,a⟩ := (cover y).mp hy
    exact ⟨_,mem_image_of_mem (cone z) m,Or.inr (mem_iUnion₂.mpr ⟨y,a,eq⟩)⟩
  · rintro ⟨_,⟨A,m,rfl⟩,hx⟩
    exact Cone.cone_mono (show A ⊆ S from fun u hu => (cover u).mpr ⟨A,m,hu⟩) hx
  · rintro _ ⟨A,m,rfl⟩
    obtain ⟨⟨V,fin,eq⟩,l,e⟩ := p _ m
    have sub : A ⊆ S := fun u hu => (cover u).mpr ⟨A,m,hu⟩
    have cv : Convex ℝ A := eq.symm ▸ convex_convexHull ℝ V
    obtain ⟨H,line,_⟩ := h.linear_piece s cv sub l e
    refine ⟨⟨insert z V,fin.insert z,?_⟩,H,fun x hx => (line x).resolve_right (not_not.mpr ?_)⟩
    · rw [Cone.cone_hull z cv,eq,← singleton_union,← singleton_union,
        convexHull_convexHull_union_right]
    rcases mem_insert_iff.mp hx with hu|hit
    · exact Or.inl hu
    obtain ⟨y,hy,seg⟩ := mem_iUnion₂.mp hit
    rw [segment_eq_image'] at seg
    obtain ⟨t,ht,eq⟩ := seg
    exact Or.inr ⟨y,hy,t,ht.1,eq⟩

theorem Along.inverse {g G : X → X} (h : Along S z w f F) (k : Along T w z g G)
    (s : RadialSkin S z) (m : MapsTo f S T) (l : LeftInvOn g f S) : Function.LeftInverse G F := by
  intro x
  obtain ⟨y,hy,t,pt,eq⟩ := s.repr x
  rw [← eq,h y hy t pt,k _ (m hy) t pt,l hy]

theorem Along.into (h : Along S z w f F) (s : RadialSkin S z)
    (m : MapsTo f S T) : MapsTo F (cone z S) (cone w T) := by
  intro x hx
  rcases mem_insert_iff.mp hx with join|hit
  · rw [join,h.apex s]
    exact Cone.apex _ _
  obtain ⟨y,hy,seg⟩ := mem_iUnion₂.mp hit
  rw [segment_eq_image'] at seg
  obtain ⟨t,ht,eq⟩ := seg
  change ray z (y-z) t = x at eq
  rw [← eq,h _ hy _ ht.1]
  refine Or.inr (mem_iUnion₂.mpr ⟨_,m hy,?_⟩)
  rw [segment_eq_image']
  exact ⟨t,ht,rfl⟩

theorem ambient (s : RadialSkin S z) (t : RadialSkin T w) (iso : PLIso S T) :
    ∃ e : X ≃ₜ X, e '' S = T ∧ e '' cone z S = cone w T ∧
      FiniteAffine (cone z S) e ∧ FiniteAffine (cone w T) e.symm := by
  obtain ⟨f,g,_,_,mf,mg,⟨l,r⟩,af,ag⟩ := iso
  obtain ⟨F,h⟩ := s.extend f w
  obtain ⟨G,k⟩ := t.extend g z
  change Along S z w f F at h
  change Along T w z g G at k
  let e : X ≃ₜ X := ⟨⟨F,G,h.inverse k s mf l,k.inverse h t mg r⟩,h.cont s af,k.cont t ag⟩
  refine ⟨e,?_,?_,h.pieces s af,k.pieces t ag⟩
  · change F '' S = T
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      rw [h.old hy]
      exact mf hy
    · exact fun y hy => ⟨g y,mg hy,(h.old (mg hy)).trans (r hy)⟩
  · exact Set.Subset.antisymm (h.into s mf).image_subset
      (fun y hy => ⟨G y,k.into t mg hy,e.apply_symm_apply y⟩)

theorem extension (s : Sphere B) (r : RadialSkin (carrier B) z) : Extension B := by
  obtain ⟨o,orig,eq⟩ := of_kernel CubeExample.domain
    (convex_kernel CubeExample.domain CubeExample.cube_convex)
  obtain ⟨e,h,a,p,q⟩ := ambient orig r s.piecewise
  rw [eq] at a p
  exact ⟨e,h,p,a.symm ▸ q⟩

theorem cubification (s : Sphere B) (r : ∃ z, RadialSkin (carrier B) z)
    (even : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ Ball K ∧ ∃ C, Mesh K B C := by
  obtain ⟨_,h⟩ := r
  exact from_extension s (extension s h) even

theorem example_skin : ∃ B, Sphere B ∧ B.card = 6 ∧ ∃ z, RadialSkin (carrier B) z := by
  obtain ⟨B,⟨s,_,_⟩,_,card⟩ := cube40_example
  obtain ⟨z,h,_⟩ := of_kernel CubeExample.domain
    (convex_kernel CubeExample.domain CubeExample.cube_convex)
  have eq : carrier B = frontier cube := Set.ext fun x => (s.skin x).symm
  refine ⟨B,⟨s.strict,s.meet,s.twice,?_⟩,card,z,eq.symm ▸ h⟩
  rw [eq]
  exact ⟨id,id,continuousOn_id,continuousOn_id,mapsTo_id _,mapsTo_id _,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,skin_affine s,skin_affine s⟩

end
end Star
end PL
end PolyHex.Prescribed.Unnumbered
