import LiftGraph
namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h l : X → ℝ}

variable (m : Mesh K B C) (r : RegularLift K C h) (neg : Negative K h)
include m in
theorem within {A} (a : A ∈ C) : A ⊆ K := fun x hx => (m.cover x).mpr ⟨A,a,hx⟩

include m in
theorem vertices {A} (a : A ∈ C) :
    (A.extremePoints ℝ).Finite ∧ A = convexHull ℝ (A.extremePoints ℝ) := by
  obtain ⟨c,rfl⟩ := (hexCell_iff_unitCube _).mpr ⟨m.compact _ a,m.convex _ a,m.cube _ a⟩
  rw [c.vertices]
  exact ⟨finite_range _,c.hull⟩

include r neg in
theorem endpoints {x} (hx : x ∈ K) :
    (x,0) ∈ slab K h ∧ (x,h x) ∈ slab K h := by
  have a := nonpositive r neg hx
  exact ⟨⟨hx,a,le_rfl⟩,⟨hx,le_rfl,a⟩⟩

include m r neg in
theorem finite_hull :
    ∃ V : Set Y, V.Finite ∧ slab K h = convexHull ℝ V := by
  let W := ⋃ A : ↥C, A.val.extremePoints ℝ
  have fw : W.Finite := finite_iUnion (fun A => (vertices m A.property).1)
  have sub : W ⊆ K := by
    intro x hx
    obtain ⟨A,ha⟩ := mem_iUnion.mp hx
    exact within m A.property ha.1
  let V := top W ∪ graph h W
  have inc : V ⊆ slab K h := by
    rintro z (⟨x,a,rfl⟩|⟨x,a,rfl⟩)
    · exact (endpoints r neg (sub a)).1
    · exact (endpoints r neg (sub a)).2
  refine ⟨V,(fw.image _).union (fw.image _),Subset.antisymm ?_ (convexHull_min inc (slab_cv r))⟩
  rintro ⟨x,t⟩ ⟨hx,lo,hi⟩
  obtain ⟨A,a,xa⟩ := (m.cover x).mp hx
  have va : A.extremePoints ℝ ⊆ W := fun _ h => mem_iUnion.mpr ⟨⟨A,a⟩,h⟩
  have endpt (g : X → ℝ) (hg : Aff g) (gv : graph g (A.extremePoints ℝ) ⊆ V) :
      (x,g x) ∈ convexHull ℝ V := by
    apply convexHull_mono gv
    rw [← graph_hull hg,← (vertices m a).2]
    exact ⟨x,xa,rfl⟩
  have cap := endpt _ (show Aff (fun _ => 0) from ⟨continuous_const,by intros; simp⟩)
    ((image_mono va).trans subset_union_left)
  obtain ⟨l,hl,_,eq⟩ := r.supports A a
  have onA (z) (hz : z ∈ A) : h z = l z := (show z ∈ equalizer K h l from eq.symm.subset hz).2
  have side : (x,h x) ∈ convexHull ℝ V := by
    rw [onA x xa]
    apply endpt l hl
    rintro _ ⟨y,b,rfl⟩
    exact Or.inr ⟨y,va b,Prod.ext rfl (onA y b.1)⟩
  have p : t ∈ segment ℝ (h x) 0 := by
    rw [segment_eq_Icc (nonpositive r neg hx)]
    exact ⟨lo,hi⟩
  obtain ⟨a,b,ha,hb,sum,e⟩ := p
  apply (convex_convexHull ℝ V).segment_subset side cap
  exact ⟨a,b,ha,hb,sum,Prod.ext (show a • x + b • x = x by rw [← add_smul,sum,one_smul]) e⟩

theorem interior_point (d : Domain K) : (interior K).Nonempty := by
  by_contra bad
  have eq := d.solid
  rw [not_nonempty_iff_eq_empty.mp bad,closure_empty] at eq
  exact d.connected.nonempty.ne_empty eq.symm

include m r neg in
theorem poly (d : Domain K) : Poly4 (slab K h) := by
  obtain ⟨V,v,e⟩ := finite_hull m r neg
  obtain ⟨x,hx⟩ := interior_point d
  obtain ⟨t,lt,gt⟩ := exists_between (neg x hx)
  exact ⟨⟨_,slab_open r hx lt gt⟩,e.symm ▸ v.isCompact_convexHull,slab_cv r,V,v,e⟩

theorem extreme_full {Q S : Set Y} (e : IsExtreme ℝ Q S) {z : Y}
    (h : z ∈ interior Q) (s : z ∈ S) : S = Q := by
  refine Subset.antisymm e.1 ?_
  intro x hx
  let f := fun t : ℝ => AffineMap.lineMap x z t
  have cont : Continuous f := by
    simp only [f,AffineMap.lineMap_apply_module']
    exact (continuous_id.smul continuous_const).add continuous_const
  have at1 : (1:ℝ) ∈ f ⁻¹' interior Q := by
    simpa only [mem_preimage,f,AffineMap.lineMap_apply_one] using h
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage cont).mem_nhds at1)
  obtain ⟨t,u,v⟩ := exists_between hb
  have pos := zero_lt_one.trans u
  have inside : f t ∈ Q := interior_subset (sub ⟨ha.trans u,v⟩)
  refine (e.2 hx inside s ?_).1
  rw [openSegment_eq_image_lineMap]
  refine ⟨t⁻¹,⟨inv_pos.mpr pos,inv_lt_one_of_one_lt₀ u⟩,?_⟩
  rw [AffineMap.lineMap_apply_module',show f t = _ from AffineMap.lineMap_apply_module' x z t,
    add_sub_cancel_right,smul_smul,inv_mul_cancel₀ pos.ne',one_smul,sub_add_cancel]

theorem finite_faces {ι : Type} [Finite ι] {Q S : Set Y} (sf : Proper4 Q S)
    (D : ι → Set Y) (ex : ∀ i, IsExtreme ℝ Q (D i))
    (all : ∀ x ∈ S, ∃ i, x ∈ D i) : ∃ i, S ⊆ D i := by
  classical
  letI := Fintype.ofFinite ι
  by_contra bad
  have miss : ∀ I : Finset ι, ∃ x ∈ S, ∀ i ∈ I, x ∉ D i := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨x,h⟩ := sf.1
      exact ⟨x,h,by simp⟩
    | @insert i I _ ih =>
      obtain ⟨x,hx,no⟩ := ih
      obtain ⟨y,hy,out⟩ := not_subset.mp (fun h => bad ⟨i,h⟩ : ¬ S ⊆ D i)
      have mid : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ openSegment ℝ x y :=
        ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
      refine ⟨_,sf.2.2.1.openSegment_subset hx hy mid,?_⟩
      intro j hj hit
      have e := (ex j).2 (sf.2.2.2.1 hx) (sf.2.2.2.1 hy) hit mid
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact out e.2
      · exact no j m e.1
  obtain ⟨x,hx,missx⟩ := miss Finset.univ
  obtain ⟨i,hi⟩ := all x hx
  exact missx i (Finset.mem_univ _) hi

end PolyHex.Prescribed.Unnumbered.Lift
