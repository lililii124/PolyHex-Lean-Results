import ReversePatch

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {w : X}
  {F q : ℕ} {Q : Grid K F q}

namespace Unbent
open Cone (ray Visible)

theorem grid_rays (l : Lists Q B) :
    ReflexRays K B w ↔ w ∈ interior K ∧ ∀ j, Reflex K {(Q.edges j).1,(Q.edges j).2} →
      Beyond K ((1/2:ℝ) • ((Q.edges j).1+(Q.edges j).2)) w := by
  refine ⟨fun h => ⟨h.1,fun j => h.2 _ _ (actual_edge Q j l)⟩,?_⟩
  rintro ⟨m,h⟩
  refine ⟨m,?_⟩
  intro x y e r
  obtain ⟨j,_,t⟩ := Finset.mem_map.mp ((l.edges _).mp e)
  change ({(Q.edges j).1,(Q.edges j).2} : Set X) = {x,y} at t
  rw [← t] at r
  have z := h j r
  rcases Set.pair_eq_pair_iff.mp t with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b] at z
  rwa [a,b,add_comm] at z

theorem reflex_open (d : Domain K) (s : Surface K B) : IsOpen {z | ReflexRays K B z} := by
  obtain ⟨_,G,l⟩ := s.grid
  let S := fun j => {z | Reflex K {(G.edges j).1,(G.edges j).2} →
    Beyond K ((1/2:ℝ) • ((G.edges j).1+(G.edges j).2)) z}
  have eq : {z | ReflexRays K B z} = interior K ∩ (⋂ j, S j) := by
    ext z
    rw [mem_setOf_eq,grid_rays l,mem_inter_iff,mem_iInter]
    rfl
  rw [eq]
  refine isOpen_interior.inter (isOpen_iInter_of_finite ?_)
  intro j
  by_cases r : Reflex K {(G.edges j).1,(G.edges j).2}
  · have hit := middle_open (G.edges j).1 (G.edges j).2
    obtain ⟨_,_,h,_,u⟩ := along (Q := G) (a := j) hit
    simpa only [S,r,true_implies] using beyond_open d h (u hit)
  simp [S,r]

theorem reached (d : Domain K) (s : Surface K B) (h : ReflexRays K B w) :
    K ⊆ reach K w := by
  obtain ⟨_,G,l⟩ := s.grid
  have z := (grid_rays (w := w) l).mp h
  refine from_anchor d (finite_exceptions d G) w z.1 ?_
  refine (finite_range (fun i : Fin B.card × Fin 4 => (G.quad i.1).v i.2)).subset ?_
  intro p b
  by_contra miss
  obtain ⟨j,r,op⟩ := locate d G (blocked_sub w b).1 (fun i k e => miss ⟨(i,k),e⟩) b.1
  exact exclude_by_exit d op (middle_open _ _) z.1 (z.2 j r) b

theorem visible_outside (h : Visible K w) {p} (b : p ∈ frontier K)
    {t : ℝ} (a : 0 < t) : ray p (p-w) t ∉ K := by
  intro y
  have k := add_pos (show (0:ℝ) < 1 from one_pos) a
  let r := (1+t)⁻¹
  have e : r ∈ Ico (0:ℝ) 1 :=
    ⟨(inv_pos.mpr k).le,inv_lt_one_of_one_lt₀ (by linarith)⟩
  have eq : (1-r) • w + r • ray p (p-w) t = p := by
    have rt : r*(1+t) = 1 := inv_mul_cancel₀ k.ne'
    ext j
    simp only [ray,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linarith only [congrArg (fun n => n*w j) rt,congrArg (fun n => n*p j) rt]
  exact b.2 (eq ▸ h _ y r e)

end Unbent
open Unbent

theorem reflex_rays_iff (d : Domain K) (s : Surface K B) :
    ReflexRays K B w ↔ Cone.Visible K w := by
  constructor
  · intro h
    refine Visibility.visible_of_open (reflex_open d s) h ?_
    intro z hz y hy t ht
    have seg : segment ℝ z y ⊆ K := reached d s hz hy
    rw [segment_symm] at seg
    exact seg ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩
  intro h
  obtain ⟨_,G,l⟩ := s.grid
  rw [grid_rays l]
  obtain ⟨x,hx⟩ := d.connected.nonempty
  refine ⟨by simpa using h x hx 0 (by simp),?_⟩
  intro j _
  have hit := edge_skin (Q := G) (a := j) (middle_open _ _)
  exact ⟨1,one_pos,fun _ ht => visible_outside h hit ht.1⟩

theorem kernel_iff_reflex_rays (d : Domain K) (s : Surface K B) :
    HasKernel K ↔ ∃ w, ReflexRays K B w := by
  constructor
  · rintro ⟨W,_,⟨z,a⟩,_,v⟩
    exact ⟨z,(reflex_rays_iff d s).mpr (v z a)⟩
  rintro ⟨w,h⟩
  exact ⟨{z | ReflexRays K B z},reflex_open d s,⟨w,h⟩,fun _ a => interior_subset a.1,
    fun _ a => (reflex_rays_iff d s).mp a⟩

end PolyHex.Prescribed.Unnumbered
