import ReflexEdges
import BoundaryTools

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem raw_edges_iff (B : Finset Tuple) (e : Set X) : e ∈ rawEdges B ↔ Edge B e := by
  classical
  simp only [rawEdges,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,Edge]
  exact exists_congr (fun v => and_congr_right (fun _ => exists_congr (fun _ => eq_comm)))

theorem edge_count (s : Surface K B) : (rawEdges B).card = 2 * B.card := by
  classical
  obtain ⟨q,Q,h⟩ := s.grid
  have eq : rawEdges B = Q.unorderedEdges := by
    ext e
    rw [raw_edges_iff,h.edges]
  rw [eq,Grid.unorderedEdges,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  let J := fun e : Fin q => {f : Fin B.card // ∃ i, Q.face_edge f i = e}
  have two (e : Fin q) : Fintype.card (J e) = 2 := by
    obtain ⟨a,b,ne,uses⟩ := Q.twice e
    let p : Bool → J e := fun x => if x then ⟨a,(uses a).mpr (.inl rfl)⟩
      else ⟨b,(uses b).mpr (.inr rfl)⟩
    have bij : Function.Bijective p := by
      constructor
      · intro x y hxy
        have val := congrArg Subtype.val hxy
        cases x <;> cases y <;> simp [p,ne,Ne.symm ne] at val ⊢
      · rintro ⟨f,hf⟩
        rcases (uses f).mp hf with rfl|rfl
        · exact ⟨true,rfl⟩
        · exact ⟨false,rfl⟩
    exact (Fintype.card_congr (Equiv.ofBijective p bij)).symm.trans Fintype.card_bool
  let p : Fin B.card × Fin 4 → Σ e, J e :=
    fun u => ⟨Q.face_edge u.1 u.2, u.1, u.2, rfl⟩
  have bij : Function.Bijective p := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ same
      have ab : a = b := congrArg (fun u : Σ e, J e => u.2.val) same
      subst b
      exact Prod.ext rfl (Q.distinct a (congrArg Sigma.fst same))
    · rintro ⟨e,f,i,rfl⟩
      exact ⟨(f,i),rfl⟩
  have count := Fintype.card_congr (Equiv.ofBijective p bij)
  simp only [Fintype.card_prod,Fintype.card_sigma,two,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at count
  omega

theorem convex_no_reflex (cv : Convex ℝ K) (e) : ¬ Reflex K e := by
  rintro ⟨x,y,_,_,r,pos,no⟩
  apply no r pos le_rfl
  refine cv.inter ((convex_ball _ _).inter ?_)
  let m := (1/2:ℝ) • (x+y)
  intro u hu v hv a b _ _ s
  change ∑ j, (y j - x j) * (u j - m j) = 0 at hu
  change ∑ j, (y j - x j) * (v j - m j) = 0 at hv
  change ∑ j, (y j - x j) * ((a • u + b • v) j - m j) = 0
  have eq (j) : (y j - x j) * ((a • u + b • v) j - m j) =
      a * ((y j - x j) * (u j - m j)) + b * ((y j - x j) * (v j - m j)) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show a * u j + b * v j - m j = a * (u j - m j) + b * (v j - m j) by
      rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,s,one_mul]]
    ring
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,hu,hv,mul_zero,add_zero]

theorem convex_reflex_count (cv : Convex ℝ K) (B) : reflexCount K B = 0 := by
  classical
  unfold reflexCount
  rw [Finset.card_eq_zero]
  ext e
  simp [convex_no_reflex cv e]

theorem compatible_kernel_size (d : Domain K) (s : Surface K B) (ker : HasKernel K)
    (δ : Tuple → Bool) :
    ∃ T, Triangulation K B δ T ∧ T.card ≤ 2 * (B.card + reflexCount K B ^ 2) := by
  obtain ⟨T,t,h⟩ := kernel_tets d s ker δ
  exact ⟨T,t,h.le.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩
end PolyHex.Prescribed.Unnumbered
