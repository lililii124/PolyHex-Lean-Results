import WarpSolid
import WarpTiles

namespace PolyHex.Prescribed.Unnumbered.Warp
open Set Cubical BoundaryQuads
noncomputable section
set_option maxHeartbeats 3200000

/-- Each supporting section is exactly its four-vertex hull. -/
theorem section_eq (f) : body (quad f) = solid ∩ {x | L f x = rhs f} := by
  refine Subset.antisymm (convexHull_min ?_ (cv.inter (convex_hyperplane (L f).isLinear _))) ?_
  · rintro _ ⟨j,rfl⟩
    exact ⟨in_solid _, tight f j⟩
  · rintro x ⟨hx,he⟩
    fin_cases f
    · exact fill0 x hx he
    · exact fill1 x hx he
    · exact fill2 x hx he
    · exact fill3 x hx he
    · exact fill4 x hx he
    · exact fill5 x hx he
    · exact fill6 x hx he
    · exact fill7 x hx he
    · exact fill8 x hx he
    · exact fill9 x hx he

theorem contact (i j) (ne : i ≠ j) :
    Contact (quad i) (body (quad i) ∩ body (quad j)) := by
  obtain ⟨g,hg⟩ := (strict i).exists_quad
  have e : IsExtreme ℝ solid (body (quad j)) := by
    rw [section_eq]
    exact PlaneCut.cell_extreme L rhs (fun _ => true) _
  have sub : body (quad i) ⊆ solid := by rw [section_eq]; exact inter_subset_left
  have ex : IsExtreme ℝ (body (quad i)) (body (quad i) ∩ body (quad j)) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy z hz seg
    have hit := e.2 (sub hx) (sub hy) hz.2 seg
    exact ⟨⟨hx,hit.1⟩,⟨hy,hit.2⟩⟩
  have no : ¬ body (quad i) ⊆ body (quad i) ∩ body (quad j) := by
    intro all
    obtain ⟨k,hk⟩ := off j i (Ne.symm ne)
    have a := (all (subset_convexHull ℝ _ (mem_range_self k))).2
    rw [section_eq] at a
    have b : L j (quad i k) = rhs j := a.2
    rw [quad,at_v] at b
    have lt : rhs j < (score j (w i k) : ℝ) := Int.cast_lt.mpr hk
    exact lt.ne b.symm
  rw [← hg] at ex no ⊢
  exact (contact_iff g ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))).mpr ⟨ex,no⟩

theorem surface : Surface solid skin := by
  refine ⟨?_,?_,twice,?_⟩
  · intro t ht
    obtain ⟨f,rfl⟩ := (mem_skin t).mp ht
    exact strict f
  · intro t ht u hu ne
    obtain ⟨f,rfl⟩ := (mem_skin t).mp ht
    obtain ⟨g,rfl⟩ := (mem_skin u).mp hu
    exact contact f g (fun e => ne (congrArg quad e))
  · intro x
    rw [closed.frontier_eq,mem_diff,inside]
    constructor
    · rintro ⟨h,hn⟩
      push_neg at hn
      obtain ⟨i,hi⟩ := hn
      refine ⟨_,(mem_skin _).mpr ⟨i,rfl⟩,?_⟩
      rw [section_eq]
      exact ⟨h,le_antisymm hi (feasible h i)⟩
    · rintro ⟨t,ht,h⟩
      obtain ⟨i,rfl⟩ := (mem_skin t).mp ht
      rw [section_eq] at h
      exact ⟨h.1,fun hi => (hi i).ne' h.2⟩

theorem rational_warped_input : RationalWarpedInput :=
  ⟨solid,skin,domain,surface,cv,warped,rat⟩

theorem example_mesh : ∃ C, Mesh solid skin C ∧ C.card ≤ 7711360 ∧ RationalMesh C := by
  obtain ⟨_,_,_,_,C,m,b,r⟩ := bicuboid_convex_bound domain surface cv ⟨v,list⟩
  exact ⟨C,m,b,r rat⟩
end
end PolyHex.Prescribed.Unnumbered.Warp
