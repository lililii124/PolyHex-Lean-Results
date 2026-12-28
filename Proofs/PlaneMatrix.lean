import TwoViews

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K D : Set X} {p : X} {ι : Type} [Finite ι] [Nonempty ι]

theorem matrix_kernel (cl : IsClosed K) (reg : closure (interior K) = K)
    (fr : p ∈ frontier K) (o : IsOpen D) (m : p ∈ D) (cv : Convex ℝ D)
    (M : ι → ι → X →ₗ[ℝ] ℝ) {d : X} (pos : ∀ i j, 0 < M i j d)
    (skin : ∀ x ∈ D ∩ frontier K, ∃ k, (∀ j, M k j p ≤ M k j x) ∧
      ∀ i, M i k x ≤ M i k p) : LocalKernel K p := by
  let P := {x ∈ D | ∃ i, ∀ j, M i j p < M i j x}
  let N := {x ∈ D | ∀ i, ∃ j, M i j x < M i j p}
  let A := range (fun q : ι × ι => M q.1 q.2)
  have f : A.Finite := finite_range _
  have good : ∀ L ∈ A, 0 < L d := by rintro _ ⟨⟨i,j⟩,rfl⟩; exact pos _ _
  obtain ⟨a,b⟩ := approach o m good
  have entry (i j : ι) : M i j ∈ A := ⟨(i,j),rfl⟩
  have pn (x) (u : x ∈ P) : x ∉ N := by
    obtain ⟨_,i,h⟩ := u
    intro r
    obtain ⟨j,t⟩ := r.2 i
    exact not_le_of_gt t (h j).le
  have up : ∀ y ∈ D, y ∉ N → ∀ z ∈ D ∩ high A p, openSegment ℝ y z ⊆ P := by
    intro y hy n z hz x hx
    have e : ¬ ∀ i, ∃ j, M i j y < M i j p := fun r => n ⟨hy,r⟩
    push_neg at e
    obtain ⟨i,t⟩ := e
    exact ⟨cv.openSegment_subset hy hz.1 hx,i,fun j =>
      above (M i j) (t j) (hz.2 _ (entry _ _)) hx⟩
  have down : ∀ y ∈ D, y ∉ P → ∀ z ∈ D ∩ low A p, openSegment ℝ y z ⊆ N := by
    intro y hy n z hz x hx
    refine ⟨cv.openSegment_subset hy hz.1 hx,?_⟩
    intro i
    have e : ¬ ∀ j, M i j p < M i j y := fun r => n ⟨hy,i,r⟩
    push_neg at e
    obtain ⟨j,t⟩ := e
    exact ⟨j,below (M i j) t (hz.2 _ (entry _ _)) hx⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x,u⟩ := Nonempty.of_closure (show (closure (D ∩ high A p)).Nonempty from ⟨p,a⟩)
  obtain ⟨y,v⟩ := Nonempty.of_closure (show (closure (D ∩ low A p)).Nonempty from ⟨p,b⟩)
  have xp : x ∈ P := ⟨u.1,i,fun j => u.2 _ (entry i j)⟩
  have yn : y ∈ N := ⟨v.1,fun j => ⟨i,v.2 _ (entry j i)⟩⟩
  refine two_views cl reg fr o m (o.inter (high_open f p)) a (o.inter (low_open f p)) b
    (linked_to xp (fun z h => up z h.1 (pn z h) x u))
    (linked_to yn (fun z h => down z h.1 (fun r => pn z r h) y v)) ?_ ?_ up down
  · rintro z ⟨h,k,r⟩ hit
    obtain ⟨j,_,t⟩ := skin z ⟨h,hit⟩
    exact not_le_of_gt (r j) (t k)
  · rintro z ⟨h,r⟩ hit
    obtain ⟨j,t,_⟩ := skin z ⟨h,hit⟩
    obtain ⟨k,w⟩ := r j
    exact not_le_of_gt w (t k)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
