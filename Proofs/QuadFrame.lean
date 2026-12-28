import QuadCross

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p a b c d : X}

abbrev Covector := X →ₗ[ℝ] ℝ

def Across (p a b c d : X) : Prop :=
  (∃ U : Covector, U (a-p) = 0 ∧ U (c-p) = 0 ∧ 0 < U (b-p) ∧ U (d-p) < 0) ∧
  ∀ x y : ℝ, ∃ L : Covector, L (a-p) = x ∧ L (c-p) = y

theorem Linked.separate (l : Linked B p a b) (s : Surface K B) :
    ∃ M : Covector, M (a-p) = 1 ∧ M (b-p) = 0 := by
  obtain ⟨ne,v,m,x,y⟩ := l
  obtain ⟨g,rfl⟩ := (s.strict _ m).exists_quad
  obtain ⟨i,h⟩ := y
  obtain ⟨L,t,q,u,v⟩ := (s.strict _ m).2 i
  have r : L p = t ∧ L b = t := by
    rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨q,u⟩
    exact ⟨u,q⟩
  obtain ⟨j,e,w⟩ := x.location
  have a0 : p ≠ a := by
    rcases w with f|f
    · rw [← e,← f]; exact g.inj.ne (by fin_cases j <;> decide)
    rw [← e,← f]; exact g.inj.ne (by fin_cases j <;> decide)
  obtain ⟨k,eq⟩ : a ∈ range g.v := w.elim (fun f => ⟨_,f⟩) (fun f => ⟨_,f⟩)
  have ha : a ∉ ({g.v i,g.v (i+1)} : Set X) := by rw [← h]; simp [a0.symm,ne]
  have lt : t < L a := by
    rw [← eq]
    exact v k (fun z => ha (by rw [← eq,z]; simp)) (fun z => ha (by rw [← eq,z]; simp))
  refine ⟨(L (a-p))⁻¹ • L,?_,?_⟩
  · exact inv_mul_cancel₀ (show L (a-p) ≠ 0 by rw [map_sub,r.1]; exact sub_ne_zero.mpr lt.ne')
  · simp only [LinearMap.smul_apply,map_sub,r.1,r.2,sub_self,smul_zero]

def Frame (p a b c : X) : Prop :=
  ∀ x y z : ℝ, ∃ L : Covector, L (a-p) = x ∧ L (b-p) = y ∧ L (c-p) = z

theorem frame (l : Linked B p a b) (s : Surface K B)
    (U : Covector) (ha : U (a-p) = 0) (hb : U (b-p) = 0) (hc : U (c-p) ≠ 0) :
    Frame p a b c := by
  obtain ⟨M,u,v⟩ := l.separate s
  obtain ⟨N,w,t⟩ := l.swap.separate s
  intro x y z
  let F : Covector := x • M + y • N
  refine ⟨F + ((z - F (c-p)) / U (c-p)) • U,?_,?_,?_⟩
  · simp [F,ha,u,t]
  · simp [F,hb,v,w]
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hc]
  ring

theorem Frame.resolve (g : Frame p a b c) (d : X) :
    ∃ x y z : ℝ, d-p = x • (a-p) + y • (b-p) + z • (c-p) := by
  let R : X →ₗ[ℝ] X :=
    { toFun := fun w => w 0 • (a-p) + w 1 • (b-p) + w 2 • (c-p)
      map_add' := by
        intro x y
        simp only [Pi.add_apply,add_smul]
        abel
      map_smul' := by
        intro x y
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_add,RingHom.id_apply] }
  have i : Function.Injective R := by
    intro x y e
    have t (a' b' c' : ℝ) :
        x 0 * a' + x 1 * b' + x 2 * c' = y 0 * a' + y 1 * b' + y 2 * c' := by
      obtain ⟨L,m,n,q⟩ := g a' b' c'
      change x 0 • (a-p) + x 1 • (b-p) + x 2 • (c-p) =
        y 0 • (a-p) + y 1 • (b-p) + y 2 • (c-p) at e
      simpa only [map_add,map_smul,smul_eq_mul,m,n,q] using congrArg L e
    funext j
    fin_cases j
    · simpa using t 1 0 0
    · simpa using t 0 1 0
    simpa using t 0 0 1
  obtain ⟨w,e⟩ := LinearMap.injective_iff_surjective.mp i (d-p)
  exact ⟨w 0,w 1,w 2,e.symm⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
