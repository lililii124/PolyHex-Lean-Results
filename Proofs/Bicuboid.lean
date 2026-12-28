import BoundaryTools
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

def ringBit (x : RingVertex) : Bool := decide ((x.1.val + x.2.val) % 2 = 1)

set_option maxHeartbeats 4000000 in
theorem panel_unique : ∀ p q : Panel,
    (∀ j, ∃ k, panelVertex p j = panelVertex q k) → p = q := by decide

theorem reading_onto : ∀ r : Reading, ∀ j, ∃ k, readAt r k = j := by decide

set_option maxHeartbeats 4000000 in
theorem panel_alternates : ∀ p : Panel, ∀ r : Reading, ∀ j : Fin 4,
    ringBit (panelVertex p (readAt r j)) ≠
      ringBit (panelVertex p (readAt r (j+1))) := by decide

theorem panel_injective {v : RingVertex → X} (inj : Function.Injective v)
    (r : Panel → Reading) : Function.Injective (panelTuple v r) := by
  intro p q eq
  apply panel_unique
  intro j
  obtain ⟨k,rfl⟩ := reading_onto (r p) j
  exact ⟨readAt (r q) k,inj (congrFun eq k)⟩

theorem bicuboid_card (shape : Bicuboid B) : B.card = 10 := by
  obtain ⟨v,inj,r,allFaces⟩ := shape
  let f : Panel ↪ Tuple := ⟨_,panel_injective inj r⟩
  have eq : B = Finset.univ.map f := by
    ext w
    rw [allFaces, Finset.mem_map]
    exact ⟨fun ⟨i,h⟩ => ⟨i,Finset.mem_univ i,h⟩,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rw [eq,Finset.card_map,Finset.card_univ]
  simp [Panel]

theorem bicuboid_coloring (shape : Bicuboid B) : ∃ c, EdgeColor B c := by
  classical
  obtain ⟨v,inj,r,allFaces⟩ := shape
  let c := Function.extend v ringBit (fun _ => false)
  have ev (a) : c (v a) = ringBit a := inj.extend_apply _ _ _
  refine ⟨c,?_⟩
  rintro x y ⟨w,hw,j,pair⟩
  obtain ⟨p,rfl⟩ := (allFaces w).mp hw
  have diff : c (panelTuple v r p j) ≠ c (panelTuple v r p (j+1)) := by
    simp only [panelTuple,ev]
    exact panel_alternates p (r p) j
  rcases Set.pair_eq_pair_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact diff
  · exact Ne.symm diff

theorem bicuboid_fill (d : Domain K) (s : Surface K B) (shape : Bicuboid B) :
    ∃ C : Finset (Set X), Mesh K B C :=
  mesh_of_even_bipartite d s (by rw [bicuboid_card shape]) (bicuboid_coloring shape)

theorem warped_bicuboid_exists (d : Domain K) (s : Surface K B) (_cv : Convex ℝ K)
    (shape : WarpedBicuboid B) : ∃ C : Finset (Set X), Mesh K B C := by
  obtain ⟨v,h,_⟩ := shape
  exact bicuboid_fill d s ⟨v,h⟩

theorem bicuboid_convex_bound (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (shape : Bicuboid B) :
    ∃ diag T, Triangulation K B diag T ∧ T.card = 20 ∧
      ∃ C, Mesh K B C ∧ C.card ≤ 7711360 ∧ (RationalSurface B → RationalMesh C) := by
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨t,_⟩ := start_convex d cv Q (fun _ => false)
  obtain ⟨diag,T,tri,num,_⟩ := h.triangulation t
  rw [bicuboid_card shape] at num
  have p := (mesh_iff_cycles d s).mp (bicuboid_fill d s shape)
  obtain ⟨C,m,b,r⟩ := size_from_tets d s p tri
  rw [num] at b
  exact ⟨diag,T,tri,num,C,m,b,r⟩

theorem bicuboid_bound_of_reduction (h : StrictKernelTarget) (d : Domain K)
    (s : Surface K B) (cv : Convex ℝ K) (shape : Bicuboid B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 161080 := by
  have e := bicuboid_card shape
  obtain ⟨C,m,b⟩ := h K B d s (convex_kernel d cv) (by rw [e])
  rw [e] at b
  exact ⟨C,m,b⟩
end PolyHex.Prescribed.Unnumbered
