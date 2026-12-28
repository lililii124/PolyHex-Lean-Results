import ExchangeShapes
import LocalWeights
import PhysicalAssignments

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Gluing.Counts Weights RealWeights SJ Set
variable {W V U : Set ℝ} {ts : Table} {c : ℕ → ℕ}

def RangeSolver (W V : Set ℝ) (c : ℕ → ℕ) (ts : Table) : Prop :=
  W ⊆ V ∧ ∀ (w : Gluing.Counts.Edge → Pair Positive) (a : Face → Positive),
    (∀ e, SmallPair W (w e)) → (∀ u, (a u).val ∈ W) → ∃ h : Face → Positive,
    (∀ u, (h u).val ∈ V) ∧ (∀ u, ¬ Inside ts u → h u = a u) ∧
    ∀ t ∈ ts, ∀ p, balance c t = some p → Admits arithmetic (piece w h p)

theorem RangeSolver.mono (h : RangeSolver W V c ts) (s : V ⊆ U) :
    RangeSolver W U c ts := by
  refine ⟨h.1.trans s,fun w a x y => ?_⟩
  obtain ⟨g,u,v⟩ := h.2 w a x y
  exact ⟨g,fun i => s (u i),v⟩

theorem range_step (w : Gluing.Counts.Edge → Pair Positive) (h g : Face → Positive)
    (r : Rule) (d : dst r ≠ src r) (f : Fits arithmetic w g r)
    (eq : ∀ u, dst r ≠ u → g u = h u)
    (edge : ∀ e, SmallPair W (w e)) (inV : ∀ u, (h u).val ∈ V)
    (sub : V ⊆ U) (step : ∀ x ∈ V, ∀ y ∈ W, ∀ z ∈ W, x / y * z ∈ U) :
    ∀ u, (g u).val ∈ U := by
  intro u
  by_cases t : dst r = u
  · subst u
    let m := w (other r)
    have s : (g (src r)).val ∈ V := by rw [eq _ d]; exact inV _
    have q : (g (site r false)).val / m.a.val = (g (site r true)).val / m.b.val := by
      change (g (pivot r,(other r).1)).val / m.a.val =
        (g (pivot r,(other r).2)).val / m.b.val
      exact congrArg Subtype.val f
    unfold dst
    unfold src at s
    have a : SmallPair W m := edge _
    cases e : r.2.2
    · simp only [e,Bool.not_false] at s
      rw [← div_mul_cancel₀ (g (site r false)).val m.a.property.ne',q]
      exact step _ s _ a.2 _ a.1
    · simp only [e,Bool.not_true] at s
      rw [← div_mul_cancel₀ (g (site r true)).val m.b.property.ne',← q]
      exact step _ s _ a.1 _ a.2
  · rw [eq _ t]
    exact sub (inV u)

theorem range_rules (hW : Scalars W) {rs : List Rule} (ok : legal ts rs = true) :
    ∃ V, Scalars V ∧ W ⊆ V ∧ ∀ (w : Gluing.Counts.Edge → Pair Positive) (a : Face → Positive),
      (∀ e, SmallPair W (w e)) → (∀ u, (a u).val ∈ W) → ∃ h : Face → Positive,
      (∀ u, (h u).val ∈ V) ∧ (∀ u, ¬ Inside ts u → h u = a u) ∧
      ∀ r ∈ rs, Fits arithmetic w h r := by
  induction rs with
  | nil => exact ⟨W,hW,Subset.rfl,fun _ a _ ha =>
      ⟨a,ha,fun _ _ => rfl,fun _ hr => False.elim (List.not_mem_nil _ hr)⟩⟩
  | cons r rs ih =>
    simp only [legal,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
    obtain ⟨⟨⟨i,d⟩,f⟩,k⟩ := ok
    obtain ⟨V,hV,sub,old⟩ := ih k
    obtain ⟨R,cR,div⟩ := hV.ratios hW
    obtain ⟨M,cM,mul⟩ := cR.products hW
    refine ⟨V ∪ M,hV.union cM,sub.trans subset_union_left,fun w a e ha => ?_⟩
    obtain ⟨h,hv,outer,fit⟩ := old w a e ha
    obtain ⟨g,first,unchanged⟩ := assign arithmetic w h r d
    refine ⟨g,range_step w h g r d first unchanged e hv subset_union_left
      (fun x hx y hy z hz => Or.inr (mul _ (div _ hx _ hy) _ hz)),?_,?_⟩
    · intro u hu
      exact (unchanged u (fun q => hu (q ▸ (show Inside ts (dst r) from i)))).trans (outer u hu)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact first
      have b := List.all_eq_true.mp f x m
      simp only [Bool.and_eq_true,bne_iff_ne] at b
      exact (fit _ m).stable (unchanged _ b.1) (unchanged _ b.2)

theorem range_certify (hW : Scalars W) {rs : List Rule}
    (ok : legal ts rs = true) (full : covers (ts.filterMap (balance c)) rs = true) :
    ∃ V, Scalars V ∧ RangeSolver W V c ts := by
  obtain ⟨V,hV,sub,f⟩ := range_rules hW ok
  refine ⟨V,hV,sub,fun w a e ha => ?_⟩
  obtain ⟨h,m,outer,fit⟩ := f w a e ha
  refine ⟨h,m,outer,?_⟩
  intro t ht p hp
  have used := List.all_eq_true.mp full p (List.mem_filterMap.mpr ⟨t,ht,hp⟩)
  have hh : p ∈ rs.map Prod.fst := by simpa using used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
  exact (fit r hr).admits

end PolyHex.Prescribed.Unnumbered.LocalScheme
