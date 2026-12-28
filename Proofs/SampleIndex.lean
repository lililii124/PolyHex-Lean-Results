import VertexList
import RayMembership

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Cubical Set BoundaryQuads

def inventory (w : HexInput) : List Point :=
  ((List.finRange w.nv).map w.point ++ (candidates w).filter (inside w)).dedup

abbrev size (w : HexInput) := (inventory w).length
def point (w : HexInput) : Fin (size w) → Point := (inventory w).get
noncomputable def place (w : HexInput) : Fin (size w) → X := cast ∘ point w

theorem size_bound (w : HexInput) : size w ≤ w.nv + (8*w.nf)^3 := by
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_append,List.length_map,List.length_finRange]
  exact Nat.add_le_add_left ((List.length_filter_le _ _).trans (candidate_count w)) _

theorem initial (w : HexInput) (i) : w.point i ∈ inventory w :=
  List.mem_dedup.mpr (List.mem_append.mpr
    (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))

def tag (w : HexInput) (i : Fin w.nv) : Fin (size w) :=
  ⟨(inventory w).indexOf (w.point i),List.indexOf_lt_length.mpr (initial w i)⟩

theorem decode (w : HexInput) (i) : place w (tag w i) = w.xyz i :=
  congrArg cast (List.indexOf_get (List.indexOf_lt_length.mpr (initial w i)))

theorem distinct (w : HexInput) : Function.Injective (place w) :=
  injective.comp (List.nodup_iff_injective_get.mp (List.nodup_dedup _))

theorem decode_corner (w : HexInput) (i j) :
    place w (tag w (w.face i j)) = w.loop i j := decode _ _

variable {K : Set X} {B : Finset Tuple} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

theorem contained (h : Represents w K B) (N : Names Q w) (i) : place w i ∈ K := by
  have hi : point w i ∈ inventory w := List.get_mem (inventory w) i.val i.isLt
  rcases List.mem_append.mp (List.mem_dedup.mp hi) with a|b
  · obtain ⟨u,_,e⟩ := List.mem_map.mp a
    obtain ⟨m,j,rfl⟩ := h.2.2.2.2.2 u
    obtain ⟨k,rfl⟩ := N.face.surjective m
    change cast (point w i) ∈ K
    rw [← e]
    change w.loop (N.face k) j ∈ K
    rw [N.read]
    exact h.1.compact.isClosed.frontier_subset ((Q.skin _).mpr ⟨k,((Q.quad k).corners j).1⟩)
  · exact (N.inside_iff h.1 _).mp (List.mem_filter.mp b).2

theorem Names.sampled (N : Names Q w) (d : Domain K) (s : Sampling.Chamber N.planes) :
    (N.planes.Region s.val).extremePoints ℝ ⊆ range (place w) := by
  intro x e
  obtain ⟨p,h,rfl⟩ := N.extreme e
  have m := (Sampling.covering N.planes d _).mpr ⟨.inl s,e.1⟩
  have h' : p ∈ inventory w := List.mem_dedup.mpr
    (List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨h,(N.inside_iff d p).mpr m⟩)))
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h'
  exact ⟨i,congrArg cast hi⟩

theorem Names.edge (N : Names Q w) (j) :
    ∃ i k, TriangleSystem.Joins (Q.edges j)
      (place w (tag w (w.face i k))) (place w (tag w (w.face i (k+1)))) := by
  obtain ⟨f,_,_,use⟩ := Q.twice j
  obtain ⟨k,hk⟩ := (use f).mpr (Or.inl rfl)
  refine ⟨N.face f,k,?_⟩
  rw [decode_corner,decode_corner,N.read,← hk]
  exact Q.ends f k

theorem Names.ends (N : Names Q w) (j) :
    (Q.edges j).1 ∈ range (place w) ∧ (Q.edges j).2 ∈ range (place w) := by
  obtain ⟨i,k,a|a⟩ := N.edge j
  · rw [a]
    exact ⟨mem_range_self _,mem_range_self _⟩
  · rw [a]
    exact ⟨mem_range_self _,mem_range_self _⟩

end PolyHex.Prescribed.Unnumbered.RatGeom
