import LinkData
namespace PolyHex.Prescribed.Unnumbered.Links
open RealWeights
variable {E T U : Type} {D : Data E T U}

theorem Walk.solve {e : E} (l : Walk D e) (w : E → Bool → Positive) (a : U → Positive)
    (skip : T) (hit : ∃ b, D.ends skip b = e) :
    ∃ h : U → Positive, (∀ u, D.fixed u → h u = a u) ∧
      ∀ t b, D.ends t b = e → t ≠ skip → Equation D w h t b := by
  classical
  obtain ⟨b,hb⟩ := hit
  obtain ⟨k,kc,_⟩ := l.covers _ _ hb
  let A (i) := w (D.ends (l.tet i) (!(l.edge i))) (l.direction i)
  let B (i) := w (D.ends (l.tet i) (!(l.edge i))) (!(l.direction i))
  obtain ⟨g,st,fin,step⟩ := interpolate A B k (a (l.point 0)) (a (l.point (Fin.last l.n)))
  have tip (i) (hi : i = 0 ∨ i = Fin.last l.n) : g i = a (l.point i) := by
    rcases hi with rfl|rfl
    · exact st
    · exact fin
  have sameVal (i j) (eq : l.point i = l.point j) : g i = g j := by
    by_cases ne : i = j
    · exact congrArg g ne
    obtain ⟨u,v⟩ := l.only i j eq ne
    rw [tip i u,tip j v,eq]
  let h (u) := if m : ∃ i, l.point i = u then g m.choose else a u
  have ok (i) : h (l.point i) = g i := by
    have m : ∃ j, l.point j = l.point i := ⟨i,rfl⟩
    rw [show h (l.point i) = _ from dif_pos m]
    exact sameVal _ _ m.choose_spec
  refine ⟨h,?_,?_⟩
  · intro u hu
    by_cases hit : ∃ i, l.point i = u
    · obtain ⟨i,rfl⟩ := hit
      exact (ok i).trans (tip _ (l.marked _ hu))
    · exact dif_neg hit
  · intro t j hj ne
    obtain ⟨i,rfl,rfl⟩ := l.covers t j hj
    have f := step i (fun eq => ne ((congrArg l.tet eq).trans kc))
    rw [← ok,← ok,l.before,l.after] at f
    unfold Equation
    dsimp only [A,B] at f
    cases d : l.direction i
    · simpa only [d,Bool.not_false] using f
    · simpa only [d,Bool.not_true] using f.symm

/-- Simultaneous singleton weights for a family of terminal tetrahedra.
The same shared triangle always receives the same positive value. -/
theorem synchronized [Fintype E] (D : Data E T U) (connected : Connected D.ends)
    (cycle : Circuit D.ends) (links : ∀ e, Nonempty (Walk D e))
    (w : E → Bool → Positive) (a : U → Positive) : Consistent D w a := by
  classical
  obtain ⟨skip,inj,m⟩ := omit_one connected cycle
  choose h fixed eq using fun e => (Classical.choice (links e)).solve w a (skip e) (m e)
  let g u := h (D.owner u) u
  have enforce (t b) (ne : t ≠ skip (D.ends t b)) : Equation D w g t b := by
    unfold Equation
    simp only [g,D.cell]
    exact eq _ t b rfl ne
  refine ⟨g,fun u hu => fixed _ u hu,fun t => (exchange_iff _).mpr ?_⟩
  by_cases s : t = skip (D.ends t false)
  · exact Or.inr (enforce _ true (fun p => D.different t (inj (s.symm.trans p))))
  · exact Or.inl (enforce _ false s)

end PolyHex.Prescribed.Unnumbered.Links
