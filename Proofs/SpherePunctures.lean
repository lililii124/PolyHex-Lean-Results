import GridBits
import SphereChart
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical Radial
noncomputable section

abbrev Shell := ↥(Metric.sphere (0 : X) 1)

def through (x v : X) := Submodule.span ℝ ({x,v} : Set X)

theorem thin (x v : X) : interior (through x v : Set X) = ∅ := by
  classical
  apply not_nonempty_iff_eq_empty.mp
  intro h
  have eq := (through x v).eq_top_of_nonempty_interior' h
  have k : Module.finrank ℝ (through x v) ≤ 2 := by
    have r := (finrank_span_finset_le_card (R:=ℝ) ({x,v} : Finset X)).trans Finset.card_le_two
    have b : (↑({x,v} : Finset X) : Set X) = {x,v} := by ext; simp
    rw [b] at r
    exact r
  rw [eq] at k
  simp [X] at k

theorem avoid_planes (x : X) {D : Set X} (fin : D.Finite) :
    Dense (⋃ v ∈ D, (through x v : Set X))ᶜ := by
  classical
  refine fin.induction_on (C := fun T => Dense (⋃ v ∈ T, (through x v : Set X))ᶜ) ?_ ?_
  · simp
  · intro v S _ _ ih
    have d : Dense (through x v : Set X)ᶜ := by
      rw [dense_iff_closure_eq,closure_compl,thin,compl_empty]
    rw [biUnion_insert,compl_union]
    exact d.inter_of_isOpen_left ih (through x v).closed_of_finiteDimensional.isOpen_compl

theorem joint (x y : Shell) {D : Set X} (fin : D.Finite) :
    ∃ z : X, z ≠ 0 ∧ (∀ v ∈ insert (0 : X) D, z ∉ through x.val v) ∧
      (∀ v ∈ insert (0 : X) D, z ∉ through y.val v) := by
  let T := insert (0 : X) D
  have cl : IsClosed (⋃ v ∈ T, (through x.val v : Set X)) :=
    (fin.insert 0).isClosed_biUnion fun v _ => (through x.val v).closed_of_finiteDimensional
  obtain ⟨z,ux,uy⟩ := ((avoid_planes x.val (fin.insert 0)).inter_of_isOpen_left
    (avoid_planes y.val (fin.insert 0)) cl.isOpen_compl).nonempty
  have no (v) (hv : v ∈ T) : z ∉ through x.val v :=
    fun k => ux (mem_iUnion₂.mpr ⟨v,hv,k⟩)
  exact ⟨z,fun e => no 0 (mem_insert _ _) (e.symm ▸ (through x.val 0).zero_mem),no,
    fun v hv k => uy (mem_iUnion₂.mpr ⟨v,hv,k⟩)⟩

theorem path (x : Shell) {D : Set X} (hx : x.val ∉ D) {z : X} (nz : z ≠ 0)
    (avoid : ∀ v ∈ insert (0 : X) D, z ∉ through x.val v) :
    ∃ T : Set Shell, IsPreconnected T ∧ x ∈ T ∧
        (⟨unit z,unit_mem nz⟩ : Shell) ∈ T ∧ ∀ u ∈ T, u.val ∉ D := by
  let I := Icc (0:ℝ) 1
  let v : ↥I → X := fun t => (1-t.val) • x.val + t.val • z
  let o : ↥I := ⟨0,le_rfl,zero_le_one⟩
  let a : ↥I := ⟨1,zero_le_one,le_rfl⟩
  have stay (t : ↥I) (ne : t.val ≠ 0) (p) (hp : p ∈ insert (0:X) D) : v t ∉ through x.val p := by
    intro k
    have xx : x.val ∈ through x.val p := Submodule.subset_span (mem_insert _ _)
    have s := (through x.val p).sub_mem k ((through x.val p).smul_mem (1-t.val) xx)
    dsimp only [v] at s
    rw [add_sub_cancel_left] at s
    exact avoid p hp (((through x.val p).smul_mem_iff ne).mp s)
  have n (t : ↥I) : v t ≠ 0 := by
    by_cases e : t.val = 0
    · simp only [v,e,sub_zero,one_smul,zero_smul,add_zero]
      exact norm_ne_zero_iff.mp (by rw [unit_norm];exact one_ne_zero)
    · exact fun h => stay t e 0 (mem_insert _ _) (h.symm ▸ (through x.val 0).zero_mem)
  let f : ↥I → Shell := fun t => ⟨unit (v t),unit_mem (n t)⟩
  have cont : Continuous v := ((continuous_const.sub continuous_subtype_val).smul
    continuous_const).add (continuous_subtype_val.smul continuous_const)
  have cf : Continuous f := (unit_cont cont n).subtype_mk _
  have start : f o = x := by
    apply Subtype.ext
    change unit (v o) = x.val
    simp [v,o,unit,unit_norm]
  have stop : f a = ⟨unit z,unit_mem nz⟩ := by
    apply Subtype.ext
    change unit (v a) = unit z
    simp [v,a]
  refine ⟨range f,isPreconnected_range cf,⟨o,start⟩,⟨a,stop⟩,?_⟩
  rintro _ ⟨t,rfl⟩ k
  by_cases e : t.val = 0
  · have e' : t = o := Subtype.ext e
    rw [e',start] at k
    exact hx k
  · have hit : unit (v t) ∈ through x.val (f t).val :=
      Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
    exact stay t e (f t).val (mem_insert_of_mem _ k)
      (((through x.val (f t).val).smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr (n t)))).mp hit)

theorem punctured {D : Set X} (fin : D.Finite) :
    IsPreconnected {x : Shell | x.val ∉ D} := by
  apply isPreconnected_closed_iff.mpr
  intro U W u w sub h k
  obtain ⟨x,hx,xu⟩ := h
  obtain ⟨y,hy,yw⟩ := k
  obtain ⟨z,nz,a,b⟩ := joint x y fin
  obtain ⟨P,p,xp,zp,m⟩ := path x hx nz a
  obtain ⟨Q,q,yq,zq,n⟩ := path y hy nz b
  have cover : P ∪ Q ⊆ {x : Shell | x.val ∉ D} :=
    union_subset (fun _ t => m _ t) (fun _ t => n _ t)
  obtain ⟨r,hr,hit⟩ := isPreconnected_closed_iff.mp (p.union' ⟨_,zp,zq⟩ q)
    U W u w (cover.trans sub) ⟨x,Or.inl xp,xu⟩ ⟨y,Or.inr yq,yw⟩
  exact ⟨r,cover hr,hit⟩

end
end PolyHex.Prescribed.Unnumbered.Pairing
