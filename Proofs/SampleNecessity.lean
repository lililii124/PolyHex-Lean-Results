import SampleMatrix

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical BoundaryQuads Sampling
variable {K : Set X} {B : Finset Tuple} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

theorem row_region (h : Represents w K B) (N : Names Q w) (r : ABC (size w)) :
    ∃ S ⊆ K, Convex ℝ S ∧ ∀ i, place w (triangleRow w (point w) r i) ∈ S := by
  obtain ⟨a,b,c⟩ := r
  unfold triangleRow
  split
  · rename_i e
    have t : Gate N.planes (place w a) (place w b) (place w c) :=
      (N.accepts_iff h.1 _ _ _).mp e
    obtain ⟨S,sub,cv,x,y,z⟩ := gate_sound N.planes h.1 (range (place w))
      _ (mem_range_self a) _ (mem_range_self b) _ (mem_range_self c) t
    refine ⟨S,sub,cv,?_⟩
    intro i
    fin_cases i
    · exact x
    · exact y
    · exact z
    · exact x
  · exact ⟨{place w a},singleton_subset_iff.mpr (contained h N a),convex_singleton _,fun _ => rfl⟩

theorem marked_side (E : Marking Q) (N : Names Q w) (i j) :
    Marking.edge E (w.loop i j) (w.loop i (j+1)) = true := by
  obtain ⟨f,rfl⟩ := N.face.surjective i
  rw [N.read]
  have z : Marking.edge E (Q.edges (Q.face_edge f j)).1 (Q.edges (Q.face_edge f j)).2 = true :=
    E.one _
  rcases Q.ends f j with a|a
  · rw [a] at z
    exact z
  · rw [a] at z
    rw [Marking.symmetric]
    exact z

theorem self_mark (E : Marking Q) {a} (ha : a ∈ K) : Marking.edge E a a = false := by
  have u : a ∈ ({a} : Set X) := rfl
  have t := Marking.triangle E (convex_singleton a) (singleton_subset_iff.mpr ha) u u u
  exact (by decide : ∀ b : Bool, Parity.addBit (Parity.addBit b b) b = false → b = false) _ t

theorem matrix_of_mark (h : Represents w K B) (N : Names Q w) (E : Marking Q) :
    (table w).Equations (fun i j => Marking.edge E (place w i) (place w j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨⟨f,j⟩,rfl⟩ := (finProdFinEquiv (m:=w.nf) (n:=4)).surjective i
    rw [side_entry]
    exact (show Marking.edge E (place w (tag w (w.face f j))) (place w (tag w (w.face f (j+1)))) =
      true by rw [decode_corner,decode_corner];exact marked_side E N f j)
  · intro f
    exact self_mark E (contained h N (tag w (w.face f 0)))
  · intro i j k m
    obtain ⟨S,sub,cv,g⟩ := row_region h N ((encode _).symm i)
    exact Marking.triangle E cv sub (g j) (g k) (g m)

end PolyHex.Prescribed.Unnumbered.RatGeom
