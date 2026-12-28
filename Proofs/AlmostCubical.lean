import LiftSolid
import LiftVertices
namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h l : X → ℝ}

variable (m : Mesh K B C) (r : RegularLift K C h) (neg : Negative K h)

include r neg in
theorem top_proper (d : Domain K) : Proper4 (slab K h) (top K) := by
  obtain ⟨x,hx⟩ := interior_point d
  refine ⟨⟨_,x,interior_subset hx,rfl⟩,?_,graph_cv zero_aff r.convex.1,?_,?_⟩
  · intro e
    have hit : (x,h x) ∈ top K := e.symm.subset (endpoints r neg (interior_subset hx)).2
    exact (neg x hx).ne (mem_graph.mp hit).2
  · rintro _ ⟨y,hy,rfl⟩
    exact (endpoints r neg hy).1
  · rintro a ha b hb _ hz ⟨s,t,hs,ht,sum,rfl⟩
    have e : s * a.2 + t * b.2 = 0 := (mem_graph.mp hz).2
    have u := mul_nonpos_of_nonneg_of_nonpos hs.le ha.2.2
    have v := mul_nonpos_of_nonneg_of_nonpos ht.le hb.2.2
    exact ⟨mem_graph.mpr ⟨ha.1,mul_left_cancel₀ hs.ne' (by rw [mul_zero]; linarith only [e,u,v])⟩,
      mem_graph.mpr ⟨hb.1,mul_left_cancel₀ ht.ne' (by rw [mul_zero]; linarith only [e,u,v])⟩⟩

include m r neg in
theorem bottom_proper {A} (a : A ∈ C) :
    Proper4 (slab K h) (graph h A) ∧
    Nonempty (Poset4 (graph h A) ≃o FacePoset CubeExample.cube) := by
  obtain ⟨l,aff,sup,eq⟩ := r.supports A a
  rw [graph_eq_of_support eq]
  obtain ⟨x,hx⟩ := m.full a
  have inK := interior_mono (within m a) hx
  have along {y} (hy : y ∈ A) : h y = l y := (eq.symm.subset hy).2
  have flat (z : Y) (hz : z ∈ slab K h) (e : z.2 = l z.1) : z ∈ graph l A :=
    mem_graph.mpr ⟨eq.subset ⟨hz.1,le_antisymm (hz.2.1.trans_eq e) (sup _ hz.1)⟩,e⟩
  obtain ⟨iso⟩ := m.cube _ a
  refine ⟨⟨⟨_,x,interior_subset hx,rfl⟩,?_,graph_cv aff (m.convex _ a),?_,?_⟩,
    ⟨(graphIso aff A).symm.trans iso⟩⟩
  · intro e
    have hit := e.symm.subset (endpoints r neg (interior_subset inK)).1
    exact (neg x inK).ne ((along (interior_subset hx)).trans (mem_graph.mp hit).2.symm)
  · rintro _ ⟨y,hy,rfl⟩
    change (y,l y) ∈ slab K h
    rw [← along hy]
    exact (endpoints r neg (within m a hy)).2
  · rintro y hy z hz _ hit ⟨s,t,hs,ht,sum,rfl⟩
    have e : s * y.2 + t * z.2 = l (s • y.1 + t • z.1) := (mem_graph.mp hit).2
    rw [aff.2 _ _ _ _ sum] at e
    have u := mul_le_mul_of_nonneg_left ((sup _ hy.1).trans hy.2.1) hs.le
    have v := mul_le_mul_of_nonneg_left ((sup _ hz.1).trans hz.2.1) ht.le
    exact ⟨flat y hy (mul_left_cancel₀ hs.ne' (by linarith only [e,u,v])),
      flat z hz (mul_left_cancel₀ ht.ne' (by linarith only [e,u,v]))⟩

def piece (K : Set X) (C : Finset (Set X)) (h : X → ℝ) : Option ↥C → Set Y
  | none => top K
  | some A => graph h A.val

include m r neg in
theorem facets (d : Domain K) (S : Set Y) :
    Facet4 (slab K h) S ↔ S = top K ∨ ∃ A ∈ C, S = graph h A := by
  let D := piece K C h
  have good (i) : Proper4 (slab K h) (D i) := by
    cases i with
    | none => exact top_proper r neg d
    | some a => exact (bottom_proper m r neg a.property).1
  have major {T} (sf : Proper4 (slab K h) T) : ∃ i, T ⊆ D i := by
    apply finite_faces sf D (fun i => (good i).2.2.2)
    rintro ⟨x,t⟩ hit
    have base : x ∈ K ∧ h x ≤ t ∧ t ≤ 0 := sf.2.2.2.1 hit
    rcases base.2.2.eq_or_lt with e|lt
    · exact ⟨none,mem_graph.mpr ⟨base.1,e⟩⟩
    rcases base.2.1.eq_or_lt with e|gt
    · obtain ⟨A,a,xa⟩ := (m.cover x).mp base.1
      exact ⟨some ⟨A,a⟩,mem_graph.mpr ⟨xa,e.symm⟩⟩
    · have inK : x ∈ interior K := by
        by_contra no
        exact (gt.trans lt).ne (r.boundary x ⟨subset_closure base.1,no⟩)
      exact (sf.2.1 (extreme_full sf.2.2.2 (slab_open r inK gt lt) hit)).elim
  have anti (i j) (sub : D i ⊆ D j) : D i = D j := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some b =>
        obtain ⟨x,hx⟩ := interior_point d
        have hit : (x,0) ∈ graph h b.val := sub ⟨x,interior_subset hx,rfl⟩
        exact ((neg x hx).ne' (mem_graph.mp hit).2).elim
    | some a =>
      obtain ⟨x,hx⟩ := m.full a.property
      cases j with
      | none =>
        have hit : (x,h x) ∈ top K := sub ⟨x,interior_subset hx,rfl⟩
        exact ((neg x (interior_mono (within m a.property) hx)).ne (mem_graph.mp hit).2).elim
      | some b =>
        have ab : a.val ⊆ b.val := fun y hy =>
          (mem_graph.mp (show (y,h y) ∈ graph h b.val from sub ⟨y,hy,rfl⟩)).1
        have xb := interior_mono ab hx
        have e : b.val ∩ a.val = b.val := FacetGeometry.extreme_interior
          (m.meet _ b.property _ a.property) xb ⟨interior_subset xb,interior_subset hx⟩
        rw [inter_eq_self_of_subset_right ab] at e
        exact congrArg (graph h) e
  have facetD (i) : Facet4 (slab K h) (D i) := by
    refine ⟨good i,fun T sf sub => ?_⟩
    obtain ⟨j,cover⟩ := major sf
    exact Subset.antisymm sub (cover.trans (anti i j (sub.trans cover)).symm.subset)
  constructor
  · rintro ⟨sf,maximal⟩
    obtain ⟨i,sub⟩ := major sf
    have e := maximal _ (good i) sub
    cases i with
    | none => exact Or.inl e
    | some a => exact Or.inr ⟨_,a.property,e⟩
  · rintro (rfl|⟨A,a,rfl⟩)
    · exact facetD none
    · exact facetD (some ⟨A,a⟩)

include m r neg in
theorem lift_to_polytope (d : Domain K) : Almost K (slab K h) := by
  refine ⟨poly m r neg d,(facets m r neg d _).mpr (Or.inl rfl),fun S f ne => ?_⟩
  obtain ⟨A,a,rfl⟩ := ((facets m r neg d S).mp f).resolve_left ne
  exact (bottom_proper m r neg a).2

end PolyHex.Prescribed.Unnumbered.Lift

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

namespace Prism
noncomputable section

abbrev I := Icc (0:ℝ) 1

def project (w : X) : Y →ₗ[ℝ] X where
  toFun z := z.1 + z.2 • w
  map_add' := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add,add_smul]
    abel
  map_smul' := by
    intro a b
    simp [smul_add,smul_smul]

variable {S : Set Y} (L : Y →ₗ[ℝ] X) (cv : Convex ℝ S) (inj : InjOn L S)

include cv inj in
theorem map_face {A : Set Y} (c : Convex ℝ A) (e : IsExtreme ℝ S A) :
    Convex ℝ (L '' A) ∧ IsExtreme ℝ (L '' S) (L '' A) := by
  refine ⟨c.linear_image _,image_mono e.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨a,b,ha,hb,sum,eq⟩
  have m := cv hx hy ha.le hb.le sum
  have eq' := inj m (e.1 hz) (by rw [map_add,map_smul,map_smul,eq])
  have both := e.2 hx hy hz ⟨a,b,ha,hb,sum,eq'⟩
  exact ⟨mem_image_of_mem _ both.1,mem_image_of_mem _ both.2⟩

def iso (cc : Convex ℝ S) (one : InjOn L S) : Poset4 S ≃o FacePoset (L '' S) where
  toFun A := ⟨L '' A.val,map_face L cc one A.property.1 A.property.2⟩
  invFun A := ⟨S ∩ L ⁻¹' A.val,cc.inter (A.property.1.linear_preimage _),inter_subset_left,by
    rintro x hx y hy _ hz ⟨a,b,ha,hb,sum,rfl⟩
    have mem : L (a • x + b • y) ∈ A.val := hz.2
    rw [map_add,map_smul,map_smul] at mem
    have both := A.property.2.2 (mem_image_of_mem L hx) (mem_image_of_mem L hy) mem
      ⟨a,b,ha,hb,sum,rfl⟩
    exact ⟨⟨hx,both.1⟩,⟨hy,both.2⟩⟩⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    change x ∈ S ∩ L ⁻¹' (L '' A.val) ↔ _
    constructor
    · rintro ⟨hx,y,hy,e⟩
      rwa [← one (A.property.2.1 hy) hx e]
    · exact fun h => ⟨A.property.2.1 h,mem_image_of_mem _ h⟩
  right_inv A := by
    apply Subtype.ext
    ext x
    change x ∈ L '' (S ∩ L ⁻¹' A.val) ↔ _
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    · intro h
      obtain ⟨y,hy,rfl⟩ := A.property.2.1 h
      exact ⟨y,⟨hy,h⟩,rfl⟩
  map_rel_iff' := by
    intro A D
    change L '' A.val ⊆ L '' D.val ↔ A.val ⊆ D.val
    refine ⟨fun s x hx => ?_,image_mono⟩
    obtain ⟨y,hy,e⟩ := s (mem_image_of_mem _ hx)
    rwa [← one (D.property.2.1 hy) (A.property.2.1 hx) e]

theorem quad_iso {v : Tuple} (s : StrictPlanar v) :
    Nonempty (Poset4 (body v ×ˢ I) ≃o FacePoset CubeExample.cube) := by
  obtain ⟨w,⟨P⟩⟩ := s.prism
  let t := fun j => v j + w
  have base (j : Fin 4) : P.cut 4 (v j) = P.rhs 4 := by
    have e := P.eq 4 (CubeExample.cycle 4 j)
      ((by decide : ∀ j, HexSupport.On 4 (CubeExample.cycle 4 j)) j)
    fin_cases j <;> exact e
  have pos : 0 < P.cut 4 w := by
    have e : P.rhs 4 < P.cut 4 (v 0 + w) := P.pos 4 (false,false,true) (by decide)
    rw [map_add,base] at e
    exact (lt_add_iff_pos_right _).mp e
  have flat : body v ⊆ {z | P.cut 4 z = P.rhs 4} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      exact base j
    · intro x hx y hy a b _ _ ab
      change P.cut 4 _ = _
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
        show P.cut 4 x = _ from hx,show P.cut 4 y = _ from hy,← add_mul,ab,one_mul]
  have inj : InjOn (project w) (body v ×ˢ I) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy eq
    change x + a • w = y + b • w at eq
    have e := congrArg (P.cut 4) eq
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      show P.cut 4 x = _ from flat hx.1,show P.cut 4 y = _ from flat hy.1] at e
    have u : a = b := mul_right_cancel₀ pos.ne' (add_left_cancel e)
    subst b
    exact Prod.ext (add_right_cancel eq) rfl
  have values : project w '' (range v ×ˢ ({0,1} : Set ℝ)) = range (HexSupport.stack v t) := by
    ext x
    constructor
    · rintro ⟨⟨y,r⟩,⟨⟨j,hj⟩,hr⟩,rfl⟩
      change v j = y at hj
      subst y
      change r = 0 ∨ r = 1 at hr
      change v j + r • w ∈ _
      rcases hr with rfl|rfl
      · rw [zero_smul,add_zero]
        exact ⟨CubeExample.cycle 4 j,by fin_cases j <;> rfl⟩
      · rw [one_smul]
        exact ⟨CubeExample.cycle 5 j,by fin_cases j <;> rfl⟩
    · rintro ⟨u,rfl⟩
      unfold HexSupport.stack
      split
      · exact ⟨(v (HexSupport.index u),1),⟨mem_range_self _,by simp⟩,
          show v (HexSupport.index u) + (1:ℝ) • w = t (HexSupport.index u) by rw [one_smul]⟩
      · exact ⟨(v (HexSupport.index u),0),⟨mem_range_self _,by simp⟩,
          show v (HexSupport.index u) + (0:ℝ) • w = v (HexSupport.index u) by rw [zero_smul,add_zero]⟩
  have eq : project w '' (body v ×ˢ I) = P.cell.body := by
    change project w '' (convexHull ℝ (range v) ×ˢ Icc (0:ℝ) 1) =
      convexHull ℝ (range (HexSupport.stack v t))
    rw [← segment_eq_Icc zero_le_one,← convexHull_pair,← convexHull_prod,
      LinearMap.image_convexHull,values]
  have i := iso (project w) ((convex_convexHull ℝ _).prod (convex_Icc _ _)) inj
  rw [eq] at i
  exact ⟨i.trans P.cell.unitCubeIso⟩

theorem reg_level (cv : Convex ℝ K) (ne : K.Nonempty) (r : ℝ) (hr : r = 0 ∨ r = 1) :
    Proper4 (K ×ˢ I) (graph (fun _ => r) K) := by
  obtain ⟨x,hx⟩ := ne
  have aff : Aff (fun _ => r) :=
    ⟨continuous_const,fun x y a b sum => by rw [← add_mul,sum,one_mul]⟩
  refine ⟨⟨_,x,hx,rfl⟩,?_,graph_cv aff cv,?_,?_⟩
  · intro eq
    have m : (x,(1:ℝ)/2) ∈ K ×ˢ I := ⟨hx,by norm_num [I]⟩
    have : (1:ℝ)/2 = r := (mem_graph.mp (eq.symm.subset m)).2
    rcases hr with rfl|rfl <;> norm_num at this
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨hu,by rcases hr with rfl|rfl <;> simp [I]⟩
  · rintro a ha b hb _ hz ⟨s,t,hs,ht,sum,rfl⟩
    have e : s * a.2 + t * b.2 = r := (mem_graph.mp hz).2
    have bounds : a.2 = r ∧ b.2 = r := by
      have u : 0 ≤ a.2 ∧ a.2 ≤ 1 := ha.2
      have v : 0 ≤ b.2 ∧ b.2 ≤ 1 := hb.2
      refine ⟨mul_left_cancel₀ hs.ne' ?_,mul_left_cancel₀ ht.ne' ?_⟩ <;>
        rcases hr with rfl|rfl <;> nlinarith
    exact ⟨mem_graph.mpr ⟨ha.1,bounds.1⟩,mem_graph.mpr ⟨hb.1,bounds.2⟩⟩

theorem reg_wall {A : Set X} (f : Facet K A) : Proper4 (K ×ˢ I) (A ×ˢ I) := by
  obtain ⟨x,hx⟩ := f.1.1
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  refine ⟨⟨(x,0),hx,z⟩,?_,f.1.2.2.1.prod (convex_Icc _ _),prod_mono f.1.2.2.2.1 Subset.rfl,?_⟩
  · intro eq
    apply f.1.2.1
    exact Subset.antisymm f.1.2.2.2.1 (fun x hx =>
      (eq.symm.subset (show (x,0) ∈ K ×ˢ I from ⟨hx,z⟩)).1)
  · rintro a ha b hb _ hz ⟨s,t,hs,ht,sum,rfl⟩
    have both := f.1.2.2.2.2 ha.1 hb.1 hz.1 ⟨s,t,hs,ht,sum,rfl⟩
    exact ⟨⟨both.1,ha.2⟩,⟨both.2,hb.2⟩⟩

def patch (K : Set X) (B : Finset Tuple) : Bool ⊕ ↥B → Set Y
  | .inl false => top K
  | .inl true => graph (fun _ => 1) K
  | .inr v => body v.val ×ˢ I

theorem build (a : Admissible K B) (hex : Nonempty (FacePoset K ≃o FacePoset CubeExample.cube)) :
    Almost K (K ×ˢ I) := by
  obtain ⟨d,s,cv,_,all⟩ := a
  obtain ⟨hx,hi⟩ := interior_point d
  have f (v : ↥B) : Facet K (body v.val) := (all _).mpr ⟨_,v.property,rfl⟩
  have good (i) : Proper4 (K ×ˢ I) (patch K B i) := by
    rcases i with (_|_)|v
    · exact reg_level cv d.connected.nonempty 0 (Or.inl rfl)
    · exact reg_level cv d.connected.nonempty 1 (Or.inr rfl)
    · exact reg_wall (f v)
  have major {T} (p : Proper4 (K ×ˢ I) T) : ∃ i, T ⊆ patch K B i := by
    apply finite_faces p (patch K B) (fun i => (good i).2.2.2)
    rintro ⟨x,t⟩ m
    have e : x ∈ K ∧ 0 ≤ t ∧ t ≤ 1 := p.2.2.2.1 m
    rcases e.2.1.eq_or_lt with eq|lo
    · exact ⟨.inl false,mem_graph.mpr ⟨e.1,eq.symm⟩⟩
    rcases e.2.2.eq_or_lt with eq|up
    · exact ⟨.inl true,mem_graph.mpr ⟨e.1,eq⟩⟩
    by_cases k : x ∈ interior K
    · have inside : (x,t) ∈ interior (K ×ˢ I) := by
        rw [interior_prod_eq,show interior I = Ioo (0:ℝ) 1 from interior_Icc]
        exact ⟨k,lo,up⟩
      exact (p.2.1 (extreme_full p.2.2.2 inside m)).elim
    · obtain ⟨v,hv,xv⟩ := (s.skin x).mp ⟨subset_closure e.1,k⟩
      exact ⟨.inr ⟨v,hv⟩,xv,e.2⟩
  refine ⟨?_,⟨good (.inl false),?_⟩,?_⟩
  · have nonempty : (interior (K ×ˢ I)).Nonempty := by
      rw [interior_prod_eq,show interior I = Ioo (0:ℝ) 1 from interior_Icc]
      exact ⟨(hx,1/2),hi,by norm_num⟩
    refine ⟨nonempty,d.compact.prod isCompact_Icc,cv.prod (convex_Icc _ _),?_⟩
    obtain ⟨c,rfl⟩ := (hexCell_iff_unitCube K).mpr ⟨d.compact,cv,hex⟩
    refine ⟨range c.corner ×ˢ ({0,1} : Set ℝ),
      (finite_range _).prod (finite_singleton 1 |>.insert 0),?_⟩
    rw [convexHull_prod,c.hull,convexHull_pair,segment_eq_Icc zero_le_one]
  · intro T p sub
    obtain ⟨i,e⟩ := major p
    have hit : (hx,0) ∈ patch K B i := e (sub ⟨hx,interior_subset hi,rfl⟩)
    rcases i with (_|_)|v
    · exact Subset.antisymm sub e
    · exact (zero_ne_one (mem_graph.mp hit).2).elim
    · have w : hx ∈ body v.val := hit.1
      exact ((f v).1.2.1 (FacetGeometry.extreme_interior (f v).1.2.2.2 hi w)).elim
  · rintro T ⟨p,maximal⟩ ne
    obtain ⟨i,e⟩ := major p
    have eq := maximal _ (good i) e
    rw [eq]
    rcases i with (_|_)|v
    · exact (ne eq).elim
    · obtain ⟨j⟩ := hex
      have aff : Aff (fun _ => 1) :=
        ⟨continuous_const,fun x y a b sum => by rw [mul_one,mul_one,sum]⟩
      exact ⟨(graphIso aff K).symm.trans j⟩
    · exact quad_iso (s.strict _ v.property)

end
end Prism


theorem degenerate_or_negative (d : Domain K) (r : RegularLift K C h) :
    (∀ x ∈ K, h x = 0) ∨ Negative K h := by
  obtain ⟨y,hy⟩ := nonempty_frontier_iff.mpr ⟨d.connected.nonempty,d.compact.ne_univ⟩
  have flat {z} (i : z ∈ interior K) (maxi : ∀ x ∈ K, h x ≤ h z) : ∀ x ∈ K, h x = 0 := by
    let S := {x | x ∈ K ∧ h x = h z}
    have ex : IsExtreme ℝ K S := by
      refine ⟨fun _ m => m.1,?_⟩
      rintro x hx w hw _ hit ⟨a,b,ha,hb,sum,rfl⟩
      have le : h (a • x + b • w) ≤ a * h x + b * h w := r.convex.2 hx hw ha.le hb.le sum
      rw [show h _ = h z from hit.2] at le
      have p := mul_le_mul_of_nonneg_left (maxi x hx) ha.le
      have q := mul_le_mul_of_nonneg_left (maxi w hw) hb.le
      have eq : a * h z + b * h z = h z := by rw [← add_mul,sum,one_mul]
      exact ⟨⟨hx,mul_left_cancel₀ ha.ne' (by linarith only [le,p,q,eq])⟩,
        ⟨hw,mul_left_cancel₀ hb.ne' (by linarith only [le,p,q,eq])⟩⟩
    have eq : K ⊆ S := (FacetGeometry.extreme_interior ex i ⟨interior_subset i,rfl⟩).symm.subset
    exact fun _ hx => (eq hx).2.trans
      ((eq (d.compact.isClosed.frontier_subset hy)).2.symm.trans (r.boundary _ hy))
  obtain ⟨z,hz,le⟩ := d.compact.exists_isMaxOn d.connected.nonempty r.cont
  by_cases i : z ∈ interior K
  · exact Or.inl (flat i fun _ h => le h)
  have zero := r.boundary z ⟨subset_closure hz,i⟩
  by_cases f : ∀ x ∈ K, h x = 0
  · exact Or.inl f
  refine Or.inr (fun x hx => lt_of_not_ge fun ge => f (flat hx ?_))
  exact fun _ h => (le h).trans (zero.le.trans ge)

theorem flat_cell (d : Domain K) (m : Mesh K B C) (r : RegularLift K C h)
    (flat : ∀ x ∈ K, h x = 0) : K ∈ C := by
  obtain ⟨x,hx⟩ := d.connected.nonempty
  obtain ⟨A,a,_⟩ := (m.cover x).mp hx
  obtain ⟨l,aff,sup,eq⟩ := r.supports A a
  have ex : IsExtreme ℝ K A := by
    rw [← eq]
    refine ⟨fun _ e => e.1,?_⟩
    rintro u hu v hv _ hit ⟨s,t,hs,ht,sum,rfl⟩
    have e := hit.2
    rw [flat _ hit.1,aff.2 _ _ _ _ sum] at e
    have p := mul_nonpos_of_nonneg_of_nonpos hs.le ((sup u hu).trans_eq (flat u hu))
    have q := mul_nonpos_of_nonneg_of_nonpos ht.le ((sup v hv).trans_eq (flat v hv))
    refine ⟨⟨hu,?_⟩,⟨hv,?_⟩⟩
    · rw [flat _ hu]
      apply mul_left_cancel₀ hs.ne'
      rw [mul_zero]
      linarith only [p,q,e]
    · rw [flat _ hv]
      apply mul_left_cancel₀ ht.ne'
      rw [mul_zero]
      linarith only [p,q,e]
  obtain ⟨z,hz⟩ := m.full a
  rwa [← FacetGeometry.extreme_interior ex (interior_mono (within m a) hz) (interior_subset hz)]

theorem from_regular (a : Admissible K B) (m : Mesh K B C) (r : RegularLift K C h) :
    ∃ Q, Almost K Q := by
  rcases degenerate_or_negative a.1 r with f|neg
  · exact ⟨_,Prism.build a (m.cube _ (flat_cell a.1 m r f))⟩
  · exact ⟨_,lift_to_polytope m r neg a.1⟩

theorem four_of_three (s : SchlegelTarget) : FourTarget := by
  intro K B a
  obtain ⟨C,h,m,r⟩ := s K B a
  exact from_regular a m r
end PolyHex.Prescribed.Unnumbered.Lift
