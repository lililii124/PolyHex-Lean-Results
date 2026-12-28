import AtlasCost
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace GridBits
open Parity
local infixl:65 " ⊕₂ " => addBit
variable {F q : ℕ} (Q : Grid K F q)

theorem picks (x : X) (hx : x ∈ frontier K) :
    ∃ v, ∀ i, x ∈ (Q.quad i).body → v ∈ range (Q.quad i).v := by
  obtain ⟨i,hi⟩ := (Q.skin x).mp hx
  let T : Set X := {y | ∀ j, x ∈ (Q.quad j).body → y ∈ (Q.quad j).body}
  have ex : IsExtreme ℝ (Q.quad i).body T := by
    refine ⟨fun _ hy => hy i hi,?_⟩
    intro a ha b hb z hz seg
    have pair (j) (hj : x ∈ (Q.quad j).body) :=
      (Q.meet i j).2 ha hb ⟨hz i hi,hz j hj⟩ seg
    exact ⟨fun j hj => (pair j hj).1.2,fun j hj => (pair j hj).2.2⟩
  have found : ∃ k, (Q.quad i).v k ∈ T := by
    by_contra no
    have sub : range (Q.quad i).v ⊆ (Q.quad i).body \ T := by
      rintro _ ⟨u,rfl⟩
      exact ⟨((Q.quad i).corners u).1,fun u' => no ⟨u,u'⟩⟩
    exact (convexHull_min sub (ex.convex_diff (Q.quad i).convex) hi).2 (fun _ h => h)
  obtain ⟨k,hk⟩ := found
  exact ⟨_,fun j hj => extremePoints_convexHull_subset (Q.corner_transfer i k (hk j hj))⟩

theorem entire_side {i j : Fin F} (ne : i ≠ j) {x y : X} (xy : x ≠ y)
    (a : x ∈ range (Q.quad i).v) (b : y ∈ range (Q.quad i).v)
    (c : x ∈ range (Q.quad j).v) (d : y ∈ range (Q.quad j).v) :
    ∃ k, Q.edge (Q.face_edge i k) = segment ℝ x y := by
  have ax : x ∈ (Q.quad i).body ∩ (Q.quad j).body :=
    ⟨subset_convexHull ℝ _ a,subset_convexHull ℝ _ c⟩
  have by' : y ∈ (Q.quad i).body ∩ (Q.quad j).body :=
    ⟨subset_convexHull ℝ _ b,subset_convexHull ℝ _ d⟩
  rcases Q.boundaryFaces.meet i j ne with empty|⟨k,single⟩|⟨k,side⟩
  · exact (show x ∈ (∅ : Set X) from empty ▸ ax).elim
  · have e : x ∈ {((Q.quad i).v k)} := single ▸ ax
    have f : y ∈ {((Q.quad i).v k)} := single ▸ by'
    exact (xy (e.trans f.symm)).elim
  · refine ⟨k,?_⟩
    rw [Q.face_edge_eq]
    have atEnd {w : X} (hw : w ∈ range (Q.quad i).v)
        (h : w ∈ (Q.quad i).body ∩ (Q.quad j).body) :
        (Q.quad i).v k = w ∨ (Q.quad i).v (k+1) = w := by
      obtain ⟨l,rfl⟩ := hw
      exact (mem_extremePoints_iff_forall_segment.mp ((Q.quad i).corners l)).2 _
        ((Q.quad i).corners k).1 _ ((Q.quad i).corners (k+1)).1 (side.subset h)
    rcases atEnd a ax with hx|hx <;> rcases atEnd b by' with hy|hy
    · exact (xy (hx.symm.trans hy)).elim
    · rw [hx,hy]
    · rw [hx,hy,segment_symm]
    · exact (xy (hx.symm.trans hy)).elim

theorem removed (i : Fin F) : ∃ z : ↥(frontier K), ∀ j, z.val ∉ Q.edge j := by
  obtain ⟨z,u,v⟩ := (Q.quad i).diagonals
  have h := (Q.quad i).convex.openSegment_subset ((Q.quad i).corners 0).1
    ((Q.quad i).corners 2).1 u
  refine ⟨⟨z,(Q.skin z).mpr ⟨i,h⟩⟩,?_⟩
  intro j hj
  obtain ⟨g,_,e⟩ := Q.side j
  have sub := (Q.quad i).center_forces (Q.meet i g)
    ((Q.quad i).convex.inter (Q.quad g).convex) ⟨h,e.1 hj⟩ u v
  have inc := sub.trans inter_subset_right
  have rev := Q.meet g i
  rw [inter_eq_self_of_subset_right inc] at rev
  have eq := Q.unique (Quad.rigid rev)
  subst g
  exact (Q.quad i).not_in_segment _ _ ((Q.quad i).center_forces e
    (convex_segment _ _) hj u v)

def tint (a : Fin 4 → Bool) : Fin 4 → Bool :=
  ![false,a 0,a 0 ⊕₂ a 1,a 0 ⊕₂ a 1 ⊕₂ a 2]

theorem tint_edge (a : Fin 4 → Bool) (h : a 0 ⊕₂ a 1 ⊕₂ a 2 ⊕₂ a 3 = false) (k : Fin 4) :
    tint a k ⊕₂ tint a (k+1) = a k := by
  fin_cases k
  · rfl
  · exact (by decide : ∀ u v : Bool, u ⊕₂ (u ⊕₂ v) = v) (a 0) (a 1)
  · exact (by decide : ∀ u v : Bool, u ⊕₂ (u ⊕₂ v) = v) (a 0 ⊕₂ a 1) (a 2)
  · exact (by decide : ∀ u v : Bool, u ⊕₂ v = false → u ⊕₂ false = v)
      _ _ h

theorem edge_cost (compact : IsCompact (frontier K)) (b : Fin q → Bool)
    (closed : ∀ i, FaceSum Q b i = false) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f, Dyadic.Symmetric f ∧ Dyadic.ClosedAt f (frontier K) δ ∧
      ∀ j n, Singular.cost f n (Singular.line (Q.edges j).1 (Q.edges j).2) = b j := by
  classical
  let l := fun i => Function.extend (Q.quad i).v (tint (b ∘ Q.face_edge i)) (fun _ => false)
  have val (i j) : l i ((Q.quad i).v j) = tint (b ∘ Q.face_edge i) j :=
    (Q.quad i).inj.extend_apply _ _ _
  have sideVal (i k x y) (xy : x ≠ y) (eq : Q.edge (Q.face_edge i k) = segment ℝ x y) :
      l i x ⊕₂ l i y = b (Q.face_edge i k) := by
    rw [Q.face_edge_eq] at eq
    have step := tint_edge (b ∘ Q.face_edge i) (closed i) k
    rcases segment_joins xy eq.symm with h|h
    · rw [show x = _ from congrArg Prod.fst h,show y = _ from congrArg Prod.snd h]
      simp only [val]
      exact step
    · rw [show x = _ from congrArg Prod.fst h,show y = _ from congrArg Prod.snd h]
      simp only [val]
      exact ((by decide : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a) _ _).trans step
  have agree : ∀ i j, ∀ x ∈ range (Q.quad i).v, ∀ y ∈ range (Q.quad i).v,
      x ∈ range (Q.quad j).v → y ∈ range (Q.quad j).v →
      l i x ⊕₂ l i y = l j x ⊕₂ l j y := by
    intro i j x a y b' c d
    by_cases ij : i = j
    · rw [ij]
    by_cases xy : x = y
    · subst y
      exact (by decide : ∀ a b : Bool, a ⊕₂ a = b ⊕₂ b) _ _
    obtain ⟨k,hk⟩ := entire_side Q ij xy a b' c d
    obtain ⟨r,hr⟩ := entire_side Q (Ne.symm ij) xy c d a b'
    rw [sideVal i k x y xy hk,sideVal j r x y xy hr,Q.different (hk.trans hr.symm)]
  let M : Atlas (frontier K) (Fin F) := {
    patch := fun i => (Q.quad i).body
    vert := fun i => range (Q.quad i).v
    closed := fun i => (finite_range (Q.quad i).v).isCompact_convexHull.isClosed
    finite := fun _ => finite_range _
    cover := Q.skin
    common := picks Q
    transfer := by
      rintro i j _ ⟨k,rfl⟩ h
      exact extremePoints_convexHull_subset (Q.corner_transfer i k h)
    label := l
    agree := agree }
  obtain ⟨δ,hδ,f,hs,hc,calcEdge⟩ := M.local_cost compact
  refine ⟨δ,hδ,f,hs,hc,?_⟩
  intro j n
  obtain ⟨i,_,_,use⟩ := Q.twice j
  obtain ⟨k,rfl⟩ := (use i).mpr (Or.inl rfl)
  obtain ⟨_,ne,_⟩ := Q.side (Q.face_edge i k)
  refine (calcEdge i _ _ ?_ ?_ ?_ n).trans (sideVal i k _ _ ne rfl)
  · change _ ∈ range (Q.quad i).v
    rcases Q.ends i k with h|h <;> rw [h] <;> exact mem_range_self _
  · change _ ∈ range (Q.quad i).v
    rcases Q.ends i k with h|h <;> rw [h] <;> exact mem_range_self _
  · change Q.edge (Q.face_edge i k) ⊆ (Q.quad i).body
    rw [Q.face_edge_eq]
    exact ((Q.quad i).sides k).1

end GridBits
end PolyHex.Prescribed.Unnumbered
