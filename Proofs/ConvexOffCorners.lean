import EdgeSlide
import FlatInterior

namespace PolyHex.Prescribed.Unnumbered.Unbent
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}
variable {F q : ℕ} {Q : Grid K F q}

theorem no_corner {a : Fin q}
    (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2) :
    ∀ i j, (Q.quad i).v j ≠ p := by
  obtain ⟨_,ne,_⟩ := Q.side a
  intro i j h
  have hit : (Q.quad i).v j ∈ Q.edge a := h.symm ▸ openSegment_subset_segment ℝ _ _ op
  have e := Q.corner_on_edge i j a hit
  change (Q.quad i).v j ∈ ({(Q.edges a).1,(Q.edges a).2} : Set X) at e
  rw [h] at e
  rcases e with l | r
  · rw [l] at op
    exact ne (left_mem_openSegment_iff.mp op)
  · change p = (Q.edges a).2 at r
    rw [r] at op
    exact ne (right_mem_openSegment_iff.mp op)

theorem full_side {a : Fin q}
    (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2)
    (i) : p ∈ (Q.quad i).body ↔ ∃ j, Q.face_edge i j = a :=
  Q.edge_incident_iff op (no_corner op) i

theorem along {a : Fin q} (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2) :
    ∃ U A, Patch K U p A ∧
      (∀ L ∈ A, L (Q.edges a).2 = L (Q.edges a).1) ∧
      openSegment ℝ (Q.edges a).1 (Q.edges a).2 ⊆ U := by
  let I := {i : Fin F // p ∈ (Q.quad i).body}
  let J := {i : Fin F // p ∉ (Q.quad i).body}
  let U := (⋃ i : J, (Q.quad i.val).body)ᶜ
  choose L n e using fun i : I => (Q.quad i.val).plane i.property
  have sub (i : I) : Q.edge a ⊆ (Q.quad i.val).body := by
    obtain ⟨j,rfl⟩ := (full_side op i.val).mp i.property
    rw [Q.face_edge_eq]
    exact ((Q.quad _).sides j).1
  refine ⟨U,range L,⟨?_,finite_range _,?_,?_⟩,?_,?_⟩
  · exact (isClosed_iUnion_of_finite (fun i : J =>
      (finite_range (Q.quad i.val).v).isClosed_convexHull)).isOpen_compl
  · rintro _ ⟨i,rfl⟩
    exact n i
  · rintro z ⟨h,b⟩
    obtain ⟨i,m⟩ := (Q.skin _).mp b
    have g : p ∈ (Q.quad i).body :=
      by_contra fun miss => h (mem_iUnion.mpr ⟨⟨i,miss⟩,m⟩)
    exact ⟨_,mem_range_self (f:=L) (⟨i,g⟩ : I),e ⟨i,g⟩ z m⟩
  · rintro _ ⟨i,rfl⟩
    exact (e i _ (sub i (right_mem_segment _ _ _))).trans
      (e i _ (sub i (left_mem_segment _ _ _))).symm
  · intro z hz bad
    obtain ⟨i,t⟩ := mem_iUnion.mp bad
    exact i.property ((full_side op i.val).mpr ((full_side hz i.val).mp t))

theorem grid_edge (d : Domain K) (l : Lists Q B) (zero : reflexCount K B = 0)
    {a : Fin q} (op : p ∈ openSegment ℝ (Q.edges a).1 (Q.edges a).2) : Local K p := by
  let x := (Q.edges a).1
  let y := (Q.edges a).2
  obtain ⟨U,A,h,r,w⟩ := along op
  have mid : (1/2:ℝ) • (x+y) ∈ openSegment ℝ x y :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,(smul_add _ _ _).symm⟩
  obtain ⟨_,ne,_⟩ := Q.side a
  have orig : Edge B {x,y} :=
    (l.edges _).mpr (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  exact edge_slide d orig ne zero (openSegment_subset_segment ℝ x y op)
    h r (((convex_openSegment x y).segment_subset op mid).trans w)

theorem local_off (d : Domain K) (l : Lists Q B) (zero : reflexCount K B = 0)
    (m : p ∈ K) (nov : ∀ i j, (Q.quad i).v j ≠ p) : Local K p := by
  by_cases inside : p ∈ interior K
  · obtain ⟨r,a,b⟩ := Metric.isOpen_iff.mp isOpen_interior p inside
    refine ⟨r,a,?_⟩
    rw [inter_eq_self_of_subset_right (b.trans interior_subset)]
    exact convex_ball _ _
  obtain ⟨f,mf⟩ := (Q.skin _).mp ⟨subset_closure m,inside⟩
  by_cases uniq : ∀ i, p ∈ (Q.quad i).body → i = f
  · obtain ⟨U,o,a,t⟩ := Q.quads_near p
    obtain ⟨L,n,e⟩ := (Q.quad f).plane mf
    refine flat d m o a L n (fun z hz => e z ?_)
    obtain ⟨i,hi,zi⟩ := t z hz
    rwa [uniq i hi] at zi
  push_neg at uniq
  obtain ⟨g,mg,ne⟩ := uniq
  obtain ⟨i,_,_,op⟩ := Q.pair_edge ne.symm mf mg nov
  exact grid_edge d l zero op

theorem finite_bad (d : Domain K) (u : Surface K B) (zero : reflexCount K B = 0) :
    {x ∈ K | ¬ Local K x}.Finite := by
  obtain ⟨_,G,l⟩ := u.grid
  refine (finite_range (fun i : Fin B.card × Fin 4 => (G.quad i.1).v i.2)).subset ?_
  rintro x ⟨hx,no⟩
  exact by_contra fun bad => no (local_off d l zero hx (fun i j e => bad ⟨(i,j),e⟩))

end PolyHex.Prescribed.Unnumbered.Unbent
