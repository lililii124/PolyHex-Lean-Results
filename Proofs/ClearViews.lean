import OpenEdgeViews

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}
variable {F q : ℕ} {Q : Grid K F q}

theorem reflex_at {j : Fin q} (d : Domain K)
    (op : p ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2) (n : ¬ Local K p) :
    Reflex K {(Q.edges j).1,(Q.edges j).2} := by
  let x := (Q.edges j).1
  let y := (Q.edges j).2
  obtain ⟨U,A,h,r,w⟩ := along op
  have mid : (1/2:ℝ) • (x+y) ∈ openSegment ℝ x y :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,(smul_add _ _ _).symm⟩
  obtain ⟨_,ne,_⟩ := Q.side j
  refine ⟨x,y,ne,rfl,1,one_pos,fun _ pos _ cv => n ?_⟩
  exact slide d ne (openSegment_subset_segment ℝ x y op)
    h r (((convex_openSegment x y).segment_subset op mid).trans w) pos cv

theorem locate (d : Domain K) (Q : Grid K F q) (m : p ∈ K)
    (nov : ∀ i j, (Q.quad i).v j ≠ p) (n : ¬ Local K p) :
    ∃ j, Reflex K {(Q.edges j).1,(Q.edges j).2} ∧
      p ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2 := by
  obtain ⟨f,mf⟩ := (Q.skin _).mp ⟨subset_closure m,fun h => n (interior_local h)⟩
  by_cases uniq : ∀ i, p ∈ (Q.quad i).body → i = f
  · exfalso
    obtain ⟨U,o,a,t⟩ := Q.quads_near p
    obtain ⟨L,nz,e⟩ := (Q.quad f).plane mf
    refine n (flat d m o a L nz (fun z hz => e z ?_))
    obtain ⟨i,hi,zi⟩ := t z hz
    rwa [uniq i hi] at zi
  push_neg at uniq
  obtain ⟨g,mg,ne⟩ := uniq
  obtain ⟨i,_,_,op⟩ := Q.pair_edge ne.symm mf mg nov
  exact ⟨_,reflex_at d op n,op⟩

/-- A whole open edge is tested from just one of its points. The
neighborhood can be different on every reflex edge. -/
def Clear (K : Set X) (x y w : X) :=
  ∃ u ∈ openSegment ℝ x y, ∃ W, Seats K u W ∧ w ∈ W

theorem symmetric {x y u v w} (eq : ({x,y} : Set X) = {u,v}) (h : Clear K x y w) :
    Clear K u v w := by
  rcases Set.pair_eq_pair_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · unfold Clear
    rwa [openSegment_symm]

theorem based (d : Domain K) (l : Lists Q B) (w : X) (m : w ∈ interior K)
    (h : ∀ x y, Edge B {x,y} → Reflex K {x,y} → Clear K x y w) :
    K ⊆ reach K w := by
  refine from_anchor d (finite_exceptions d Q) w m ?_
  refine (finite_range (fun i : Fin F × Fin 4 => (Q.quad i.1).v i.2)).subset ?_
  intro p b
  by_contra miss
  obtain ⟨j,r,op⟩ := locate d Q (blocked_sub w b).1 (fun i k e => miss ⟨(i,k),e⟩) b.1
  obtain ⟨u,a,W,z,t⟩ := h _ _ (actual_edge Q j l) r
  exact unblocked d op a z t b

theorem kernel_of_clear (d : Domain K) (u : Surface K B)
    {W : Set X} (o : IsOpen W) (ne : W.Nonempty) (m : W ⊆ interior K)
    (h : ∀ w ∈ W, ∀ x y, Edge B {x,y} → Reflex K {x,y} → Clear K x y w) :
    HasKernel K := by
  obtain ⟨_,Q,l⟩ := u.grid
  refine ⟨W,o,ne,m.trans interior_subset,fun z hz => Visibility.visible_of_open o hz ?_⟩
  intro w hw y hy t ht
  have sub : segment ℝ w y ⊆ K := based d l w (m hw) (h w hw) hy
  rw [segment_symm] at sub
  exact sub ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩

end PolyHex.Prescribed.Unnumbered.Unbent
