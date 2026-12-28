import QuadFacing
import FanPlanes

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem four_facing (s : Surface K B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 4) : FacingPlanes B p := by
  rcases h.eq_or_lt with e|e
  · by_cases g : FlatFan B p
    · exact (g.cone hp s).facing
    obtain ⟨_,_,_,_,r⟩ := ring_at s e
    obtain ⟨_,_,_,_,k,u⟩ := r.choose s g
    exact k.facing u s hp
  exact (TrivalentAt.cone ⟨adjacent_finite _ _,by omega⟩ hp s).facing

theorem four_chart (d : Puncturable K) (s : Surface K B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 4) : Chart K p :=
  local_chart d.compact (d.compact.isClosed.frontier_subset (hp.skin s))
    ((four_facing s hp h).kernel d.compact.isClosed d.solid s (hp.skin s))

theorem domain_five (d : Puncturable K) (s : Surface K B) :
    Domain K ↔ ∀ p, ListedPoint B p → 5 ≤ (adjacent B p).ncard →
      ¬ FacingPlanes B p → Chart K p := by
  rw [domain_test d s]
  constructor
  · exact fun h p m b => h p m (by omega)
  intro h p m _ f
  exact h p m (lt_of_not_ge (fun n => f (four_facing s m n))) f

theorem sphere_five (s : Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔ ∀ p, ListedPoint B p →
      5 ≤ (adjacent B p).ncard → ¬ FacingPlanes B p → Chart (enclosed B) p := by
  obtain ⟨d,t⟩ := s.puncturable
  rw [embedded_corners s,← domain_iff_corners d t,domain_five d t]

theorem four_domain (s : Sphere B)
    (h : ∀ p, ListedPoint B p → (adjacent B p).ncard ≤ 4) :
    Domain (enclosed B) ∧ Surface (enclosed B) B := by
  obtain ⟨d,t⟩ := s.puncturable
  exact ⟨(domain_test d t).mpr (fun p m _ n => (n (four_facing t m (h _ m))).elim),t⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads PL.Neighborhood
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem four_fan_bounds (d : Domain K) (s : Surface K B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 4) (fan : ReflexFan K B p) :
    (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card) ∧
      (B.card % 2 = 0 → ∃ C, Mesh K B C ∧ C.card = 16108 * B.card) :=
  fan_bound d s (d.compact.isClosed.frontier_subset (hp.skin s))
    ((four_facing s hp h).kernel d.compact.isClosed d.solid s (hp.skin s)) fan

theorem PL.sphere_cubification_four_fan (s : PL.Sphere B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 4) (fan : ReflexFan (PL.enclosed B) B p)
    (even : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ PL.Ball K ∧ ∃ C, Mesh K B C ∧ C.card = 16108 * B.card := by
  have l := four_facing s.puncturable.2 hp h
  obtain ⟨_,m⟩ := s.ray_kernel.mp ((s.fan_iff hp fan).mpr l)
  obtain ⟨d,t,b,_,q⟩ := PL.sphere_cubification_rays s m even
  exact ⟨_,d,t,b,q⟩

end PolyHex.Prescribed.Unnumbered
