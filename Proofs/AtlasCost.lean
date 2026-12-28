import Atlas

namespace PolyHex.Prescribed.Unnumbered.Atlas
open Set Cubical Parity
local infixl:65 " ⊕₂ " => addBit
noncomputable section
variable {S : Set X} {I : Type} (M : Atlas S I)

def vertices := ⋃ i, M.vert i

def star (v : X) : Set X :=
  (M.vertices \ {v})ᶜ ∩ (⋃ i : {j // v ∉ M.vert j}, M.patch i.val)ᶜ

theorem mem_star {x v : X} :
    x ∈ M.star v ↔ (x ∈ M.vertices → x = v) ∧ ∀ i, x ∈ M.patch i → v ∈ M.vert i := by
  classical
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨fun h => by_contra (fun ne => hx ⟨h,ne⟩),?_⟩
    intro i hi
    by_contra hn
    exact hy (mem_iUnion.mpr ⟨⟨i,hn⟩,hi⟩)
  · rintro ⟨h,k⟩
    refine ⟨fun hn => hn.2 (h hn.1),?_⟩
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.2 (k i.1 hi)

theorem uniform [Finite I] (compact : IsCompact S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ pick : X → X, ∀ x ∈ S, Metric.ball x δ ⊆ M.star (pick x) := by
  classical
  have opened (v) : IsOpen (M.star v) :=
    ((finite_iUnion M.finite).diff _).isClosed.isOpen_compl.inter
      (isClosed_iUnion_of_finite (fun i : {j // v ∉ M.vert j} => M.closed i.val)).isOpen_compl
  have cover : S ⊆ ⋃ v, M.star v := by
    intro x hx
    apply mem_iUnion.mpr
    by_cases h : x ∈ M.vertices
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨x,M.mem_star.mpr ⟨fun _ => rfl,fun j => M.transfer i j x hi⟩⟩
    · obtain ⟨v,hv⟩ := M.common x hx
      exact ⟨v,M.mem_star.mpr ⟨fun u => (h u).elim,hv⟩⟩
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric compact opened cover
  have all : ∀ x, ∃ v, x ∈ S → Metric.ball x δ ⊆ M.star v := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨v,hv⟩ := h x hx
      exact ⟨v,fun _ => hv⟩
    · exact ⟨x,fun u => (hx u).elim⟩
  choose pick hp using all
  exact ⟨δ,hδ,pick,hp⟩

open scoped Classical in
def diff (x y : X) : Bool :=
  if h : ∃ i, x ∈ M.vert i ∧ y ∈ M.vert i then
    M.label h.choose x ⊕₂ M.label h.choose y
  else false

theorem diff_eq {i : I} {x y : X} (u : x ∈ M.vert i) (v : y ∈ M.vert i) :
    M.diff x y = M.label i x ⊕₂ M.label i y := by
  have h : ∃ i, x ∈ M.vert i ∧ y ∈ M.vert i := ⟨i,u,v⟩
  rw [diff,dif_pos h]
  exact M.agree _ _ _ h.choose_spec.1 _ h.choose_spec.2 u v

theorem symm (x y : X) : M.diff x y = M.diff y x := by
  by_cases h : ∃ i, x ∈ M.vert i ∧ y ∈ M.vert i
  · obtain ⟨i,a,b⟩ := h
    rw [M.diff_eq a b,M.diff_eq b a]
    exact (by decide : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a) _ _
  · have g : ¬ ∃ i, y ∈ M.vert i ∧ x ∈ M.vert i :=
      fun ⟨i,a,b⟩ => h ⟨i,b,a⟩
    rw [diff,dif_neg h,diff,dif_neg g]

/-- A single radius works on all patches, with no convexity needed for the patches. -/
theorem local_cost [Finite I] (compact : IsCompact S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : X → X → Bool, Dyadic.Symmetric f ∧ Dyadic.ClosedAt f S δ ∧
      ∀ i x y, x ∈ M.vert i → y ∈ M.vert i → segment ℝ x y ⊆ M.patch i →
        ∀ n, Singular.cost f n (Singular.line x y) = M.label i x ⊕₂ M.label i y := by
  obtain ⟨δ,hδ,p,h⟩ := M.uniform compact
  let f := fun x y => M.diff (p x) (p y)
  refine ⟨δ,hδ,f,fun _ _ => M.symm _ _,?_,?_⟩
  · intro x y z hx hy hz dxy _ dzx
    obtain ⟨i,hi⟩ := (M.cover x).mp hx
    have a := (M.mem_star.mp (h x hx (Metric.mem_ball_self hδ))).2 i hi
    have b := (M.mem_star.mp (h y hy (Metric.mem_ball.mpr dxy))).2 i hi
    have c := (M.mem_star.mp (h z hz (Metric.mem_ball.mpr (dist_comm z x ▸ dzx)))).2 i hi
    unfold f
    rw [M.diff_eq a b,M.diff_eq b c,M.diff_eq c a]
    exact (by decide : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ (b ⊕₂ c) ⊕₂ (c ⊕₂ a) = false) _ _ _
  · intro i x y hx hy sub n
    have onPatch {a : X} (ha : a ∈ segment ℝ x y) :=
      M.mem_star.mp (h a ((M.cover a).mpr ⟨i,sub ha⟩) (Metric.mem_ball_self hδ))
    have vx := (onPatch (left_mem_segment ℝ x y)).1 (mem_iUnion.mpr ⟨i,hx⟩)
    have vy := (onPatch (right_mem_segment ℝ x y)).1 (mem_iUnion.mpr ⟨i,hy⟩)
    rw [Singular.cost_line, Dyadic.lift_telescope (f:=f) (convex_segment x y)
      (fun a => M.label i (p a))
      (fun _ _ ha hb => M.diff_eq ((onPatch ha).2 i (sub ha)) ((onPatch hb).2 i (sub hb)))
      n (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)]
    rw [← vx,← vy]

end
end PolyHex.Prescribed.Unnumbered.Atlas
