import ResidualTemplates
import CommonVertices

namespace PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
open Set Cubical TileCert
open Turns (Point)

variable (B : Patch)
def FaceAt (W : Set X) := ∃ i, IsExtreme ℝ (Tet (B.C.v i)) W

def Display {m : ℕ} (x : Fin m → X) (l : List (Fin m)) :=
  ∃ i, ∀ j ∈ l, x j ∈ Tet (B.C.v i)

theorem display {m : ℕ} {x : Fin m → X} {l : List (Fin m)}
    {D : List (List Point)} {k : ℤ} {f : X → X}
    (s : B.C.HasSkin ((fun W => f '' W) '' traces D k))
    {tri : List Point} (h : tri ∈ D)
    (sub : ∀ j ∈ l, ∃ a ∈ tri, f (a.real k) = x j) : B.Display x l := by
  obtain ⟨i,hi⟩ := s.2 (f '' hull tri k) ⟨_,⟨tri,h,rfl⟩,rfl⟩
  refine ⟨i,fun j hj => hi.1.2.2.2.1 ?_⟩
  obtain ⟨a,ha,m⟩ := sub j hj
  exact ⟨_,subset_convexHull ℝ _ ⟨a,ha,rfl⟩,m⟩

theorem retain {m : ℕ} {x : Fin m → X} {l : List (Fin m)}
    {W : Set X} (eq : B.P = convexHull ℝ (range x))
    (cv : Convex ℝ W) (ex : IsExtreme ℝ B.P W) (view : B.Display x l)
    (sel : ∀ j, x j ∈ W → j ∈ l) : B.FaceAt W := by
  obtain ⟨i,hi⟩ := view
  refine ⟨i,ex.mono ((B.C.subset i).trans B.sub) ?_⟩
  rw [eq] at ex
  rw [PyramidFaces.generated_by_vertices cv ex]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨⟨j,rfl⟩,h⟩
  exact hi j (sel j h)

def Sides4 (x : Fin 4 → X) :=
  B.P = convexHull ℝ (range x) ∧ B.Display x [0,2,3] ∧
  B.Display x [1,2,3] ∧ B.Display x [0,1]

def Sides5 (x : Fin 5 → X) :=
  B.P = convexHull ℝ (range x) ∧ B.Display x [1,2,4] ∧
  B.Display x [2,3,4] ∧ B.Display x [3,0,4] ∧ B.Display x [0,1]

variable {B}

theorem Sides4.keep {x : Fin 4 → X} (h : B.Sides4 x) {W : Set X}
    (cv : Convex ℝ W) (ex : IsExtreme ℝ B.P W)
    (a : x 0 ∈ W → x 1 ∈ W → x 2 ∉ W)
    (b : x 0 ∈ W → x 1 ∈ W → x 3 ∉ W) : B.FaceAt W := by
  obtain ⟨eq,l,r,e⟩ := h
  by_cases ha : x 0 ∈ W
  · by_cases hb : x 1 ∈ W
    · refine B.retain eq cv ex e ?_
      intro j
      fin_cases j <;> simp [a ha hb,b ha hb]
    · refine B.retain eq cv ex l ?_
      intro j
      fin_cases j <;> simp [hb]
  · refine B.retain eq cv ex r ?_
    intro j
    fin_cases j <;> simp [ha]

theorem Sides5.keep {x : Fin 5 → X} (h : B.Sides5 x) {W : Set X}
    (cv : Convex ℝ W) (ex : IsExtreme ℝ B.P W)
    (a : x 0 ∈ W → x 1 ∈ W → x 4 ∉ W)
    (c : x 0 ∈ W → x 2 ∉ W) (d : x 1 ∈ W → x 3 ∉ W) : B.FaceAt W := by
  obtain ⟨eq,r,f,l,e⟩ := h
  by_cases ha : x 0 ∈ W <;> by_cases hb : x 1 ∈ W
  · refine B.retain eq cv ex e ?_
    intro j
    fin_cases j <;> simp [c ha,d hb,a ha hb]
  · refine B.retain eq cv ex l ?_
    intro j
    fin_cases j <;> simp [c ha,hb]
  · refine B.retain eq cv ex r ?_
    intro j
    fin_cases j <;> simp [d hb,ha]
  · refine B.retain eq cv ex f ?_
    intro j
    fin_cases j <;> simp [ha,hb]

theorem ordinary_face {v : Fin 4 → X} (h : AffineIndependent ℝ v) {W : Set X}
    (ex : IsExtreme ℝ (ordinary h).P W) : (ordinary h).FaceAt W := ⟨(0 : Fin 1),ex⟩

end PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
