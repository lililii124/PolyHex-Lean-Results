import ReverseView
import EmbeddedMesh

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

theorem local_open {x : X} (h : x ∈ interior S) : LocalKernel S x := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp isOpen_interior x h
  have m : x ∈ Metric.ball x r := Metric.mem_ball_self pos
  exact ⟨Metric.ball x r,Metric.ball x r,Metric.isOpen_ball,m,
    Metric.isOpen_ball,subset_closure m,fun _ hy _ hz =>
      ((convex_ball x r).segment_subset hy.1 hz).trans (sub.trans interior_subset)⟩

theorem both_sides {n q : ℕ} (d : Puncturable K) (Q : Grid K n q)
    (e : ↥(frontier K) ≃ₜ Pairing.Shell) :
    IsConnected (interior K) ∧ IsConnected Kᶜ := by
  have c := d.compact.isClosed
  have m : (interior K).Nonempty := Nonempty.of_closure
    (d.solid.symm ▸ d.connected.nonempty)
  have t := WeakProof.finite_exceptions d Q
  refine ⟨⟨m,connected_side c d.solid d.compact.ne_univ e t⟩,
    nonempty_compl.mpr d.compact.ne_univ,?_⟩
  let D := (interior K)ᶜ
  have dc : IsClosed D := isOpen_interior.isClosed_compl
  have i : interior D = Kᶜ := by rw [show D = (interior K)ᶜ from rfl,interior_compl,d.solid]
  have r : closure (interior D) = D := by rw [i,closure_compl]
  have p : D ≠ univ := by
    intro u
    obtain ⟨x,a⟩ := m
    exact (show x ∈ D from u.symm.subset (mem_univ x)) a
  have f : frontier D = frontier K := by
    rw [frontier,dc.closure_eq,i,frontier,c.closure_eq]
    ext x
    simp only [D,mem_diff,mem_compl_iff,not_not,and_comm]
  have h : Nonempty (↥(frontier D) ≃ₜ Pairing.Shell) := by rw [f];exact ⟨e⟩
  obtain ⟨g⟩ := h
  rw [← i]
  apply connected_side dc r p g
  apply t.subset
  intro x a
  have k : x ∈ K := by
    by_contra out
    exact a.2 (local_open (by rw [i]; exact out))
  exact ⟨k,fun l => a.2 (opposite c Q l)⟩

theorem separates {B : Finset Tuple} (s : Sphere B) :
    IsConnected (interior (enclosed B)) ∧ IsConnected (enclosed B)ᶜ ∧
    (carrier B)ᶜ = interior (enclosed B) ∪ (enclosed B)ᶜ ∧
    Disjoint (interior (enclosed B)) (enclosed B)ᶜ ∧
    ∀ D : Set X, IsPreconnected D → D ⊆ (carrier B)ᶜ →
      D ⊆ interior (enclosed B) ∨ D ⊆ (enclosed B)ᶜ := by
  obtain ⟨d,b⟩ := s.puncturable
  have f : frontier (enclosed B) = carrier B := Set.ext fun x => b.skin x
  have h : Nonempty (↥(frontier (enclosed B)) ≃ₜ Pairing.Shell) := by
    rw [f,← s.skin]
    exact s.home
  obtain ⟨g⟩ := h
  obtain ⟨_,Q,_⟩ := b.grid
  obtain ⟨i,o⟩ := both_sides d Q g
  have n : Disjoint (interior (enclosed B)) (enclosed B)ᶜ :=
    Set.disjoint_left.mpr fun _ a t => t (interior_subset a)
  have r : (carrier B)ᶜ = interior (enclosed B) ∪ (enclosed B)ᶜ := by
    rw [← f,frontier,d.compact.isClosed.closure_eq]
    ext x
    simp only [mem_compl_iff,mem_diff,mem_union]
    tauto
  refine ⟨i,o,r,n,?_⟩
  intro D c sub
  rw [r] at sub
  by_cases m : (D ∩ interior (enclosed B)).Nonempty
  · exact Or.inl (IsPreconnected.subset_left_of_subset_union isOpen_interior
      d.compact.isClosed.isOpen_compl n sub m c)
  exact Or.inr fun x a => (sub a).resolve_left (fun k => m ⟨x,a,k⟩)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
