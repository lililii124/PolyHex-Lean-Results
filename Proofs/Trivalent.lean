import ThreeSides
import CornerCones

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem TrivalentAt.cone (tri : TrivalentAt B p) (hp : ListedPoint B p) (s : Surface K B) :
    CornerCone B p := by
  classical
  by_cases h : FlatFan B p
  · exact h.cone hp s
  let I := {v : B // p ∈ body v.val}
  let J : Finset X := tri.1.toFinset
  have hj (y) : y ∈ J ↔ y ∈ adjacent B p := tri.1.mem_toFinset
  choose M hM hL hU using fun i : I =>
    orient_faces tri hp s h _ i.val.property i.property
  refine ⟨range M,finite_range M,⟨∑ y ∈ J, (y-p),?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [map_sum]
    apply Finset.sum_pos'
    · intro y hy
      rw [map_sub]
      exact sub_nonneg.mpr (hL i _ ((hj _).mp hy))
    obtain ⟨z,m,u⟩ := hU i
    exact ⟨z,(hj z).mpr m,by rw [map_sub]; exact sub_pos.mpr u⟩
  intro v b m
  let j : I := ⟨⟨v,b⟩,m⟩
  refine ⟨⟨_,mem_range_self j,hM j⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact neighbors_half hp s _ (hL i) b m

theorem cone_chart (d : Puncturable K) (s : Surface K B) (hp : ListedPoint B p)
    (c : CornerCone B p) : Chart K p := by
  obtain ⟨v,b,i,rfl⟩ := hp
  have hit : v i ∈ frontier K := (s.skin _).mpr ⟨v,b,subset_convexHull ℝ _ (mem_range_self i)⟩
  exact local_chart d.compact (d.compact.isClosed.frontier_subset hit) (c.kernel d s hit)

theorem trivalent_chart (d : Puncturable K) (s : Surface K B)
    (hp : ListedPoint B p) (tri : (adjacent B p).ncard ≤ 3) : Chart K p :=
  cone_chart d s hp (TrivalentAt.cone ⟨adjacent_finite B p,tri⟩ hp s)

theorem check_high_valence (d : Puncturable K) (s : Surface K B) :
    Domain K ↔ ∀ p, ListedPoint B p → 4 ≤ (adjacent B p).ncard → ¬ CornerCone B p → Chart K p := by
  constructor
  · rintro D _ ⟨v,b,i,rfl⟩ _ _
    exact (domain_iff_corners d s).mp D _ b i
  intro test
  apply (domain_iff_corners d s).mpr
  intro v b i
  have hp : ListedPoint B (v i) := ⟨v,b,i,rfl⟩
  by_cases c : CornerCone B (v i)
  · exact cone_chart d s hp c
  rcases le_or_gt 4 (adjacent B (v i)).ncard with m|m
  · exact test _ hp m c
  exact trivalent_chart d s hp (by omega)

theorem embedded_high_valence (s : Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔
    ∀ p, ListedPoint B p → 4 ≤ (adjacent B p).ncard → ¬ CornerCone B p → Chart (enclosed B) p := by
  obtain ⟨d,t⟩ := s.puncturable
  rw [embedded_corners s,← domain_iff_corners d t,check_high_valence d t]

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
