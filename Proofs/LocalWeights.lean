import LocalScheme

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Gluing.Counts Weights
variable {W : Type} {R : Arithmetic W} {w : Edge → Pair W} {h : Face → W}

theorem Fits.admits {r : Rule} (q : Fits R w h r) : Admits R (piece w h r.1) := by
  cases e : r.2.1
  · exact Or.inl (by simpa only [Fits, pivot, other, e, Bool.false_eq_true, if_false] using q)
  · exact Or.inr (by simpa only [Fits, pivot, other, e, if_true] using q)

theorem Fits.stable {r : Rule} (q : Fits R w h r) {g : Face → W}
    (a : g (src r) = h (src r)) (b : g (dst r) = h (dst r)) : Fits R w g r := by
  have site_eq (i : Bool) : g (site r i) = h (site r i) := by
    rcases (by decide : ∀ x y : Bool, x = y ∨ x = !y) i r.2.2 with e|e
    · exact e.symm ▸ b
    · exact e.symm ▸ a
  have ov : over g (pivot r) (other r) = over h (pivot r) (other r) :=
    congrArg₂ Pair.mk (site_eq false) (site_eq true)
  rw [Fits,ov]
  exact q

theorem assign (R : Arithmetic W) (w : Edge → Pair W) (h : Face → W) (r : Rule)
    (d : dst r ≠ src r) :
    ∃ g : Face → W, Fits R w g r ∧ ∀ u, dst r ≠ u → g u = h u := by
  let m := w (other r)
  let next := if r.2.2 then R.mul (R.div (h (src r)) m.a) m.b
                         else R.mul (R.div (h (src r)) m.b) m.a
  let g (u : Face) := if dst r = u then next else h u
  have same (u) (ne : dst r ≠ u) : g u = h u := if_neg ne
  have out : g (dst r) = next := if_pos rfl
  have inp := same _ d
  refine ⟨g,exchange_of_cross R _ _ ?_,same⟩
  change R.mul (g (site r false)) m.b = R.mul (g (site r true)) m.a
  change g (dst r) = (if r.2.2 then _ else _) at out
  unfold dst at out
  unfold src at inp
  cases e : r.2.2
  · simp only [e,Bool.false_eq_true,if_false,Bool.not_false] at out inp
    rw [out,inp]
    change R.mul (R.mul (R.div (h (src r)) m.b) m.a) m.b = R.mul (h (site r true)) m.a
    rw [R.assoc,R.comm m.a,← R.assoc,R.div_mul]
    simp only [src,e,Bool.not_false]
  · simp only [e,if_true,Bool.not_true] at out inp
    rw [out,inp]
    rw [R.assoc,R.comm m.b,← R.assoc,R.div_mul]
    simp only [src,e,Bool.not_true]

theorem solve (R : Arithmetic W) (w : Edge → Pair W) (a : Face → W)
    {ts : List Gluing.Counts.Tet} {rs : List Rule} (ok : legal ts rs = true) :
    ∃ h : Face → W, (∀ u, ¬ Inside ts u → h u = a u) ∧ ∀ r ∈ rs, Fits R w h r := by
  induction rs with
  | nil => exact ⟨a,fun _ _ => rfl,fun _ hr => False.elim (List.not_mem_nil _ hr)⟩
  | cons r rs ih =>
    simp only [legal,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
    obtain ⟨⟨⟨i,d⟩,f⟩,k⟩ := ok
    obtain ⟨h,outer,fit⟩ := ih k
    obtain ⟨g,first,unchanged⟩ := assign R w h r d
    refine ⟨g,?_,?_⟩
    · intro u hu
      exact (unchanged u (fun e => hu (e ▸ (show Inside ts (dst r) from i)))).trans (outer u hu)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact first
      have b := List.all_eq_true.mp f x m
      simp only [Bool.and_eq_true,bne_iff_ne] at b
      exact (fit _ m).stable (unchanged _ b.1) (unchanged _ b.2)

theorem certify (R : Arithmetic W) {c : ℕ → ℕ} {ts : List Gluing.Counts.Tet}
    (rs : List Rule) (ok : legal ts rs = true)
    (full : covers (ts.filterMap (balance c)) rs = true) : Solvable R c ts := by
  intro w a
  obtain ⟨h,outer,fit⟩ := solve R w a ok
  refine ⟨h,outer,?_⟩
  intro t ht p hp
  have used := List.all_eq_true.mp full p (List.mem_filterMap.mpr ⟨t,ht,hp⟩)
  have hh : p ∈ rs.map Prod.fst := by simpa using used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
  exact (fit r hr).admits

end PolyHex.Prescribed.Unnumbered.LocalScheme
