import FlatTransport

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}

def reach (K : Set X) (a : X) := {x | segment ℝ a x ⊆ K}

theorem reach_open (op : IsOpen K) (a : X) : IsOpen (reach K a) :=
  tube continuous_const continuous_id op

theorem reach_closed (cl : IsClosed K) (a : X) : IsClosed (reach K a) := by
  have eq : reach K a = ⋂ t : Icc (0:ℝ) 1,
      (fun x => (1-t.val) • a + t.val • x) ⁻¹' K := by
    ext x
    rw [mem_iInter]
    constructor
    · exact fun h t => h ⟨1-t.val,t.val,sub_nonneg.mpr t.property.2,t.property.1,
        sub_add_cancel _ _,rfl⟩
    · rintro h _ ⟨u,v,b,c,e,rfl⟩
      rw [eq_sub_of_add_eq e]
      exact h ⟨v,c,by linarith⟩
  rw [eq]
  exact isClosed_iInter fun _ => cl.preimage
    (continuous_const.add (continuous_const.smul continuous_id))

theorem reflected (a b : X) (s t : ℝ) :
    let f := fun t : ℝ => (1-t) • a + t • b
    f s ∈ openSegment ℝ (f t) (f (2*s-t)) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem chord {a b : X} (u : a ∈ interior K) (v : b ∈ interior K)
    (h : segment ℝ a b ⊆ K) (reg : ∀ z ∈ segment ℝ a b, Local K z) :
    segment ℝ a b ⊆ interior K := by
  let f := fun t : ℝ => (1-t) • a + t • b
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have mem (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) : f t ∈ segment ℝ a b :=
    ⟨1-t,t,sub_nonneg.mpr m.2,m.1,sub_add_cancel _ _,rfl⟩
  let S := f ⁻¹' interior K
  have left : (0:ℝ) ∈ S := by simpa [S,f] using u
  have right : (1:ℝ) ∈ S := by simpa [S,f] using v
  have cover : Icc (0:ℝ) 1 ⊆ S ∪ interior Sᶜ := by
    intro t ht
    by_cases m : t ∈ S
    · exact Or.inl m
    right
    have l := lt_of_le_of_ne ht.1 (fun he => m (he ▸ left))
    have r := lt_of_le_of_ne ht.2 (fun he => m (he.symm ▸ right))
    obtain ⟨w,pos,cv⟩ := reg _ (mem t ht)
    let V := f ⁻¹' Metric.ball (f t) w
    let g := fun s => 2*t-s
    let W := V ∩ g ⁻¹' (V ∩ Ioo (0:ℝ) 1)
    have j : IsOpen V := Metric.isOpen_ball.preimage c
    have o : IsOpen W := j.inter ((j.inter isOpen_Ioo).preimage
      (continuous_const.sub continuous_id))
    have vt : t ∈ V := Metric.mem_ball_self pos
    have wt : t ∈ W := ⟨vt,by
      change g t ∈ V ∩ Ioo (0:ℝ) 1
      rw [show g t = t by unfold g; ring]
      exact ⟨vt,l,r⟩⟩
    refine interior_maximal ?_ o wt
    rintro s ⟨hs,bw,q⟩ ins
    have fst : f s ∈ interior (K ∩ Metric.ball (f t) w) := by
      rw [interior_inter,Metric.isOpen_ball.interior_eq]
      exact ⟨ins,hs⟩
    have snd : f (g s) ∈ K ∩ Metric.ball (f t) w :=
      ⟨h (mem _ (Ioo_subset_Icc_self q)),bw⟩
    exact m (interior_mono inter_subset_left
      (cv.openSegment_interior_self_subset_interior fst snd (reflected a b t s)))
  have all := isPreconnected_Icc.subset_left_of_subset_union
    (isOpen_interior.preimage c) isOpen_interior
    (disjoint_left.mpr (fun z p q => (show z ∈ Sᶜ from interior_subset q) p))
    cover ⟨0,left_mem_Icc.mpr zero_le_one,left⟩
  rintro _ ⟨x,y,g,t,e,rfl⟩
  rw [eq_sub_of_add_eq e]
  exact all (show y ∈ Icc (0:ℝ) 1 from ⟨t,by linarith⟩)

end PolyHex.Prescribed.Unnumbered.Unbent
