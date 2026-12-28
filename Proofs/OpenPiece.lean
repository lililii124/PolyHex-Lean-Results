import BareColor

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

variable {S T : Set X} {f : X → X}

theorem open_preimage (cf : ContinuousOn f S) (o : IsOpen T) :
    ∃ U : Set X, IsOpen U ∧ ∀ x ∈ S, x ∈ U ↔ f x ∈ T := by
  obtain ⟨W,cl,e⟩ := continuousOn_iff_isClosed.mp cf Tᶜ o.isClosed_compl
  refine ⟨Wᶜ,cl.isOpen_compl,fun x hx => ?_⟩
  have h : f x ∈ Tᶜ ↔ x ∈ W :=
    ⟨fun p => (e.subset ⟨p,hx⟩).1,fun p => (e.symm.subset ⟨p,hx⟩).1⟩
  exact (not_congr h.symm).trans not_not

theorem open_part {I : Set (Set X)} (fin : I.Finite) (cl : ∀ A ∈ I, IsClosed A)
    (cov : ∀ x ∈ S, ∃ A ∈ I, x ∈ A)
    {V : Set X} (v : IsOpen V) (pos : V.Nonempty) (vs : V ⊆ S) :
    ∃ A ∈ I, (V ∩ interior A).Nonempty := by
  classical
  by_contra neg
  have aux (L : Finset (Set X)) (h : ↑L ⊆ I) :
      ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ V ∧ ∀ A ∈ L, Disjoint G A := by
    induction L using Finset.induction_on with
    | empty => exact ⟨V,v,pos,Subset.rfl,by simp⟩
    | @insert A L _ ih =>
      have a := h (Finset.mem_insert_self A L)
      obtain ⟨G,g,t,b,w⟩ := ih (fun _ hy => h (Finset.mem_insert_of_mem hy))
      have no : ¬ G ⊆ A := by
        intro ga
        obtain ⟨x,mx⟩ := t
        exact neg ⟨A,a,x,b mx,interior_maximal ga g mx⟩
      obtain ⟨x,l,y⟩ := Set.not_subset.mp no
      refine ⟨G ∩ Aᶜ,g.inter (cl A a).isOpen_compl,⟨x,l,y⟩,inter_subset_left.trans b,?_⟩
      intro D d
      rcases Finset.mem_insert.mp d with rfl|m
      · exact disjoint_left.mpr (fun _ p h => p.2 h)
      exact (w _ m).mono_left inter_subset_left
  obtain ⟨G,_,⟨x,h⟩,s,d⟩ := aux fin.toFinset (fun _ m => fin.mem_toFinset.mp m)
  obtain ⟨A,a,hit⟩ := cov x (vs (s h))
  exact disjoint_left.mp (d A (fin.mem_toFinset.mpr a)) h hit

theorem piece (p : FiniteAffine S f) {U : Set X} (o : IsOpen U) (ne : U.Nonempty)
    (sub : U ⊆ S) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∃ l : X →ᵃ[ℝ] X, EqOn f l V := by
  obtain ⟨I,fin,cov,cert⟩ := p
  have cl (A) (a : A ∈ I) : IsClosed A := by
    obtain ⟨W,w,e⟩ := (cert A a).1
    exact e.symm ▸ w.isCompact_convexHull.isClosed
  obtain ⟨A,a,h⟩ := open_part fin cl (fun x m => (cov x).mp m) o ne sub
  obtain ⟨l,b⟩ := (cert A a).2
  exact ⟨_,o.inter isOpen_interior,h,inter_subset_left,l,b.mono
    (inter_subset_right.trans interior_subset)⟩

theorem linear_injective {V : Set X} (o : IsOpen V) (ne : V.Nonempty)
    {l : X →ᵃ[ℝ] X} (inj : InjOn l V) : Function.Injective l.linear := by
  obtain ⟨x,hx⟩ := ne
  have zero (v : X) (h : l.linear v = 0) : v = 0 := by
    obtain ⟨t,pos,m⟩ := PlaneCut.small_step o hx v
    rw [add_comm] at m
    have eq : l (t • v + x) = l.linear (t • v) + l x := l.map_vadd x _
    rw [map_smul,h,smul_zero,zero_add] at eq
    exact (smul_eq_zero.mp (add_left_eq_self.mp (inj m hx eq))).resolve_left pos.ne'
  intro u v eq
  exact sub_eq_zero.mp (zero (u-v) (by rw [map_sub,eq,sub_self]))

theorem open_affine {V : Set X} (o : IsOpen V) (ne : V.Nonempty)
    {l : X →ᵃ[ℝ] X} (inj : InjOn l V) : IsOpen (l '' V) := by
  have j := linear_injective o ne inj
  let L := LinearEquiv.ofBijective l.linear ⟨j,LinearMap.injective_iff_surjective.mp j⟩
  let h := L.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight (l 0))
  have eq : (l : X → X) = h := by
    funext y
    have e : l (y+0) = l.linear y + l 0 := l.map_vadd 0 y
    rw [add_zero] at e
    exact e
  rw [eq]
  exact h.isOpenMap V o

end PolyHex.Prescribed.Unnumbered.PL
