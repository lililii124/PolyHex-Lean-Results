import WarpData
import ConvexDomain

namespace PolyHex.Prescribed.Unnumbered.Warp
open Set Cubical BoundaryQuads
noncomputable section
set_option maxHeartbeats 3200000

theorem closed : IsClosed solid := PlaneCut.cell_closed L rhs _
theorem cv : Convex ℝ solid := PlaneCut.cell_convex L rhs _

theorem in_solid (u : RingVertex) : v u ∈ solid := by
  intro i
  change rhs i ≤ L i (v u)
  rw [at_v,rhs]
  exact Int.cast_le.mpr (weak i u)

theorem inside (x : X) : x ∈ interior solid ↔ ∀ i, rhs i < L i x := by
  rw [solid,PlaneCut.interior_cell L rhs nz]
  rfl

theorem full : (interior solid).Nonempty := by
  refine ⟨0,(inside 0).mpr (fun i => ?_)⟩
  rw [map_zero,rhs]
  exact_mod_cast below i

theorem compact : IsCompact solid := by
  refine (isCompact_Icc (a:=fun _ : Fin 3 => (-100:ℝ)) (b:=fun _ => 100)).of_isClosed_subset
    closed ?_
  intro x hx
  have h (i) : rhs i ≤ L i x := hx i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [eval,rhs,pl0,pl1,pl2,pl3,pl4,pl5] at h0 h1 h2 h3 h4 h5
  constructor <;> intro k <;> fin_cases k <;> simp <;> linarith only [h0,h1,h2,h3,h4,h5]

theorem domain : Domain solid := convex_domain compact cv full

theorem mem_skin (t) : t ∈ skin ↔ ∃ f, quad f = t := by
  classical
  simp [skin]

theorem numbered : ∀ p, panel (num p) = p := by decide

theorem list : PanelList skin v := by
  refine ⟨inj,fun _ => (0,false),?_⟩
  intro t
  rw [mem_skin]
  have eq (p) : panelTuple v (fun _ => (0,false)) p = fun j => v (panelVertex p j) := by
    funext j
    simp [panelTuple,readAt]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨panel f,eq _⟩
  · rintro ⟨p,rfl⟩
    refine ⟨num p,?_⟩
    rw [eq]
    funext j
    unfold quad w
    rw [numbered]

theorem warped : WarpedBicuboid skin := ⟨v,list,independent⟩
theorem rat : RationalSurface skin := by
  intro t ht k
  obtain ⟨f,rfl⟩ := (mem_skin t).mp ht
  intro j
  refine ⟨(pts (w f k).1 (w f k).2 j : ℚ),?_⟩
  simp [quad,v]

theorem numbered_inj : Function.Injective quad := by
  intro f g eq
  by_contra ne
  obtain ⟨j,h⟩ := off f g ne
  have e := tight f j
  rw [eq,quad,at_v] at e
  have hh : rhs f < (score f (w g j) : ℝ) := Int.cast_lt.mpr h
  exact hh.ne e.symm

def same (f : Fin 10) (j : Fin 4) (g : Fin 10) (k : Fin 4) : Prop :=
  (w f j = w g k ∧ w f (j+1) = w g (k+1)) ∨
  (w f j = w g (k+1) ∧ w f (j+1) = w g k)

instance (f j g k) : Decidable (same f j g k) := by unfold same; infer_instance

theorem pair_table : ∀ f j, f ≠ nextFace f j ∧
    ∀ g, (∃ k, same f j g k) ↔ g = f ∨ g = nextFace f j := by decide

theorem same_iff (f j g k) : side (quad g) k = side (quad f) j ↔ same f j g k := by
  have ne : w f j ≠ w f (j+1) := (by decide : ∀ f j, w f j ≠ w f (j+1)) f j
  constructor
  · intro h
    rcases segment_joins (inj.ne ne) h.symm with eq|eq
    · exact Or.inl ⟨inj (congrArg Prod.fst eq),inj (congrArg Prod.snd eq)⟩
    · exact Or.inr ⟨inj (congrArg Prod.fst eq),inj (congrArg Prod.snd eq)⟩
  · unfold side quad
    rintro (⟨a,b⟩|⟨a,b⟩)
    · rw [a,b]
    · rw [a,b,segment_symm]

theorem twice (A) (h : ∃ t ∈ skin, ∃ j, side t j = A) :
    ∃ t ∈ skin, ∃ u ∈ skin, t ≠ u ∧ ∀ z ∈ skin, (∃ j, side z j = A) ↔ z = t ∨ z = u := by
  obtain ⟨t,ht,j,rfl⟩ := h
  obtain ⟨f,rfl⟩ := (mem_skin t).mp ht
  obtain ⟨ne,tab⟩ := pair_table f j
  have allq (g) := (mem_skin _).mpr ⟨g,rfl⟩
  refine ⟨_,allq f,_,allq (nextFace f j),numbered_inj.ne ne,?_⟩
  intro z hz
  obtain ⟨g,rfl⟩ := (mem_skin z).mp hz
  rw [numbered_inj.eq_iff,numbered_inj.eq_iff,← tab]
  exact exists_congr (same_iff f j g)
end
end PolyHex.Prescribed.Unnumbered.Warp
