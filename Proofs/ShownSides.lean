import KeptFaces

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical TileCert Frame
open Projection (F H)
open Turns (Point)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

section
open TileCert.TA
theorem baseTA (j : Fin 4) :
    physical coords p0 k j.val = referenceTetra j := by
  fin_cases j <;> funext t <;> fin_cases t <;>
    norm_num [physical,coords,List.getD,p0,p1,p2,p3,k,Point.real,referenceTetra]

theorem sidesTA {x : Fin 4 → X} {w : Fin 4 → ℝ} {e : H ≃ₗ[ℝ] H}
    (h : Realizes e.toLinearMap referenceTetra x w) :
    (tunnelA e h.positive).Sides4 x := by
  let B := tunnelA e h.positive
  have skin : B.C.HasSkin ((fun W => F e.toLinearMap '' W) '' traces skin k) :=
    skin_exact.mapRest e h.positive (finite_range _).isCompact_convexHull (TetPassage.subset false)
  have send (j : Fin 4) :
      F e.toLinearMap ((![p0,p1,p2,p3] : Fin 4 → Point) j |>.real k) = x j := by
    rw [← h.vertices j,← baseTA j]
    fin_cases j <;> rfl
  refine ⟨h.hull,?_,?_,?_⟩
  · refine B.display skin (tri := [p0,p2,p3])
      (List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p0,List.mem_cons_self _ _,send 0⟩
    · exact ⟨p2,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 2⟩
    · exact ⟨p3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 3⟩
  · refine B.display skin (tri := [p1,p2,p3])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p1,List.mem_cons_self _ _,send 1⟩
    · exact ⟨p2,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 2⟩
    · exact ⟨p3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 3⟩
  · refine B.display skin (tri := [p0,p1,p5])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨p0,List.mem_cons_self _ _,send 0⟩
    · exact ⟨p1,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 1⟩

end

section
open TileCert.TB
theorem baseTB (j : Fin 4) :
    physical coords p0 k j.val = referenceTetra j := by
  fin_cases j <;> funext t <;> fin_cases t <;>
    norm_num [physical,coords,List.getD,p0,p1,p2,p3,k,Point.real,referenceTetra]

theorem sidesTB {x : Fin 4 → X} {w : Fin 4 → ℝ} {e : H ≃ₗ[ℝ] H}
    (h : Realizes e.toLinearMap referenceTetra x w) :
    (tunnelB e h.positive).Sides4 x := by
  let B := tunnelB e h.positive
  have skin : B.C.HasSkin ((fun W => F e.toLinearMap '' W) '' traces skin k) :=
    skin_exact.mapRest e h.positive (finite_range _).isCompact_convexHull (TetPassage.subset false)
  have send (j : Fin 4) :
      F e.toLinearMap ((![p0,p1,p2,p3] : Fin 4 → Point) j |>.real k) = x j := by
    rw [← h.vertices j,← baseTB j]
    fin_cases j <;> rfl
  refine ⟨h.hull,?_,?_,?_⟩
  · refine B.display skin (tri := [p0,p2,p3])
      (List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p0,List.mem_cons_self _ _,send 0⟩
    · exact ⟨p2,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 2⟩
    · exact ⟨p3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 3⟩
  · refine B.display skin (tri := [p1,p2,p3])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p1,List.mem_cons_self _ _,send 1⟩
    · exact ⟨p2,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 2⟩
    · exact ⟨p3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 3⟩
  · refine B.display skin (tri := [p0,p1,p5])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨p0,List.mem_cons_self _ _,send 0⟩
    · exact ⟨p1,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 1⟩

end

section
open TileCert.PA
theorem basePA (j : Fin 5) :
    physical coords p0 k j.val = referencePyramid j := by
  fin_cases j <;> funext t <;> fin_cases t <;>
    norm_num [physical,coords,List.getD,p0,p1,p2,p3,p4,k,Point.real,referencePyramid]

theorem sidesPA {x : Fin 5 → X} {w : Fin 5 → ℝ} {e : H ≃ₗ[ℝ] H}
    (h : Realizes e.toLinearMap referencePyramid x w) :
    (turn e h.positive).Sides5 x := by
  let B := turn e h.positive
  have skin : B.C.HasSkin ((fun W => F e.toLinearMap '' W) '' traces skin k) :=
    skin_exact.mapRest e h.positive Turns.roof_compact (iUnion_subset (Turns.band_sub false))
  have send (j : Fin 5) :
      F e.toLinearMap ((![p0,p1,p2,p3,p4] : Fin 5 → Point) j |>.real k) = x j := by
    rw [← h.vertices j,← basePA j]
    fin_cases j <;> rfl
  refine ⟨h.hull,?_,?_,?_,?_⟩
  · refine B.display skin (tri := [p1,p2,p4])
      (List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p1,List.mem_cons_self _ _,send 1⟩
    · exact ⟨p2,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 2⟩
    · exact ⟨p4,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 4⟩
  · refine B.display skin (tri := [p2,p3,p4])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p2,List.mem_cons_self _ _,send 2⟩
    · exact ⟨p3,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 3⟩
    · exact ⟨p4,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 4⟩
  · refine B.display skin (tri := [p3,p0,p4])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨p3,List.mem_cons_self _ _,send 3⟩
    · exact ⟨p0,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 0⟩
    · exact ⟨p4,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),send 4⟩
  · refine B.display skin (tri := [p0,p1,p18])
      (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))) ?_
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨p0,List.mem_cons_self _ _,send 0⟩
    · exact ⟨p1,List.mem_cons_of_mem _ (List.mem_cons_self _ _),send 1⟩

end

end PolyHex.Prescribed.Unnumbered.LocalScheme
