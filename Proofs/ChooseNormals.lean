import PanelPatch

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {v : Tuple} {c : X}

namespace PanelTest

theorem orient (d : PL.ClosedBody K) (s : Surface K B)
    (a : v ∈ B) (m : c ∈ body v ∩ patch B v)
    {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (flat : ∀ x ∈ body v, L x = L c) :
    ∃ M : X →ₗ[ℝ] ℝ, M ≠ 0 ∧ (∀ x ∈ body v, M x = M c) ∧
      ∃ U : Set X, IsOpen U ∧ c ∈ U ∧ (∀ x ∈ U, M x < M c → x ∈ K) ∧
        ∀ x ∈ U, M c < M x → x ∉ K := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp (op B v) c m.2
  let D := Metric.ball c r
  have o : IsOpen D := Metric.isOpen_ball
  have n : c ∈ D := Metric.mem_ball_self pos
  have fr : c ∈ frontier K := (s.skin _).mpr ⟨v,a,m.1⟩
  obtain ⟨z,ne,k,e⟩ := Decode.off_in isOpen_interior o n
    (d.solid.symm.subset (d.compact.isClosed.frontier_subset fr)) nz (L c)
  have side (x) (h : x ∈ D) (t : L x ≠ L c) :
      (z ∈ K ↔ x ∈ K) ↔ (L z < L c ↔ L x < L c) :=
    PL.Winding.body_sides o (convex_ball c r) n d fr nz (L c)
      (fun _ b f => flat _ (single s (sub b) f)) k h ne t
  rcases lt_or_gt_of_ne ne with u|u
  · refine ⟨L,nz,flat,D,o,n,?_,?_⟩
    · intro x h q
      exact ((side x h q.ne).mpr (iff_of_true u q)).mp (interior_subset e)
    intro x h q l
    exact (lt_asymm q) (((side x h q.ne').mp (iff_of_true (interior_subset e) l)).mp u)
  refine ⟨-L,neg_ne_zero.mpr nz,fun x h => congrArg Neg.neg (flat x h),D,o,n,?_,?_⟩
  · intro x h q
    have w : L c < L x := neg_lt_neg_iff.mp q
    exact ((side x h w.ne').mpr (iff_of_false (lt_asymm u) (lt_asymm w))).mp
      (interior_subset e)
  intro x h q l
  have w : L x < L c := neg_lt_neg_iff.mp q
  exact lt_asymm u (((side x h w.ne).mp (iff_of_true (interior_subset e) l)).mpr w)

theorem choose_normal (d : PL.ClosedBody K) (s : Surface K B) (a : v ∈ B) :
    ∃ L, NormalAtPanel K v L := by
  obtain ⟨g,rfl⟩ := (s.strict _ a).exists_quad
  obtain ⟨p,h⟩ := g.diagonals
  have m := center s a h
  obtain ⟨L,n,e⟩ := g.plane m.1
  obtain ⟨M,t,r,f⟩ := orient d s a m n e
  exact ⟨M,t,fun _ k => (r _ k).trans (r _ (g.corners 0).1).symm,p,h,f⟩

end PanelTest

theorem normal_list (d : PL.ClosedBody K) (s : Surface K B) : ∃ L, NormalList K B L := by
  classical
  have one (v : Tuple) : ∃ L, v ∈ B → NormalAtPanel K v L := by
    by_cases a : v ∈ B
    · obtain ⟨L,u⟩ := PanelTest.choose_normal d s a
      exact ⟨L,fun _ => u⟩
    exact ⟨0,fun h => (a h).elim⟩
  choose L h using one
  exact ⟨L,h⟩

end PolyHex.Prescribed.Unnumbered
