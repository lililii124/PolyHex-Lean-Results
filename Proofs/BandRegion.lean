import BandRoute
import Residue

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)

theorem block_closed (p : Plan Q) (d : Domain K) (u) : IsClosed (p.block u) := by
  unfold block
  rcases numbering u.2 with _|(_|j)
  · exact (p.f.compact _).isClosed
  · rw [← (p.pyramid_targets u.1 d).2.2.2]
    exact (finite_range _).isClosed_convexHull
  · rw [← (p.nondegenerate u.1 j).2]
    exact (finite_range _).isClosed_convexHull

theorem footprint_owner (i : Fin (F/2)) (b : Bool) (a : BandId F) : home a = owner i b ↔ ∃ j, a = arc i b j := by
  rcases a with ⟨k,c,(_|j)⟩ <;> cases b <;> cases c <;>
    simp [home,Prod.mk.injEq,channel,owner,arc]

theorem footprint_link (i : Fin (F/2)) (b : Bool) (a : BandId F) : home a = channel i b ↔ a = link i b := by
  rcases a with ⟨k,c,(_|j)⟩ <;> cases b <;> cases c <;>
    simp [home,Prod.mk.injEq,channel,owner,link]

def footprint (u) := ⋃ a : {a : BandId F // home a = u}, (line D a.val).body

theorem footprint_mem (u x) : x ∈ footprint D u ↔
    ∃ a, home a = u ∧ x ∈ (line D a).body := by
  rw [footprint,mem_iUnion]
  exact ⟨fun ⟨a,m⟩ => ⟨a.val,a.property,m⟩,fun ⟨a,h,m⟩ => ⟨⟨a,h⟩,m⟩⟩

theorem arc_support (i b) : footprint D (owner i b) =
    Projection.F (ramp D i b).toLinearMap '' (⋃ j, Turns.band false j) := by
  rw [image_iUnion]
  ext x
  rw [footprint_mem,mem_iUnion]
  constructor
  · rintro ⟨a,h,hx⟩
    obtain ⟨j,rfl⟩ := (footprint_owner i b a).mp h
    exact ⟨j,hx⟩
  · rintro ⟨j,hx⟩
    exact ⟨arc i b j,rfl,hx⟩

theorem link_support (i b) : footprint D (channel i b) =
    Projection.F (path D i b).toLinearMap '' TetPassage.solid false := by
  rw [← link_body]
  ext x
  rw [footprint_mem]
  constructor
  · rintro ⟨a,h,hx⟩
    rw [(footprint_link _ _ _).mp h] at hx
    exact hx
  · exact fun h => ⟨link i b,rfl,h⟩

theorem clip (d : Domain K) (u) : (patches D u).R = Residue.rest (p.block u) (footprint D u) := by
  have left (i b) : (patches D (owner i b)).R =
      Residue.rest (p.block (owner i b)) (footprint D (owner i b)) := by
    rw [← ramp_eq D d,arc_support]
    cases b <;> rfl
  have right (i b) : (patches D (channel i b)).R =
      Residue.rest (p.block (channel i b)) (footprint D (channel i b)) := by
    rw [← path_eq D d,link_support]
    cases b <;> rfl
  have bare (i) (k : Fin 6) (lo : 4 ≤ k.val) : footprint D (i,k) = ∅ := by
    ext x
    rw [footprint_mem]
    refine iff_of_false ?_ (fun h => h.elim)
    rintro ⟨⟨j,b,(_|s)⟩,e,_⟩ <;> cases b <;>
      simp [home,Prod.mk.injEq,channel,owner] at e <;> obtain ⟨_,rfl⟩ := e <;> contradiction
  obtain ⟨i,k⟩ := u
  fin_cases k
  · exact left i false
  · exact right i false
  · exact right i true
  · exact left i true
  all_goals
    rw [bare _ _ (by decide),Residue.rest,diff_empty,
      Residue.regular_convex (p.block_closed d _) (p.block_convex _) (p.block_full d _),
      ← on_block D d]
    rfl

theorem footprint_regular (u) : closure (interior (footprint D u)) = footprint D u :=
  Residue.regular_union _ (fun a => (line D a.val).G.cell.closed)
    (fun a => (line D a.val).G.cell.convex) (fun a => (line D a.val).G.full)

theorem global_cover (d : Domain K) :
    K = support (line D) ∪ region (patches D) := by
  have eq := coarse_cover D d
  have inside (u) : p.block u ⊆ K :=
    (on_block D d u).symm.subset.trans
      ((subset_iUnion (fun l => (patches D l).P) u).trans eq.subset)
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun a =>
    (line_inside D d a).trans (inside _)) (iUnion_subset fun u =>
      (patches D u).sub.trans ((on_block D d u).subset.trans (inside u))))
  intro x hx
  obtain ⟨u,hu⟩ := mem_iUnion.mp (eq.symm.subset hx)
  have inc : footprint D u ⊆ p.block u := by
    intro y hy
    obtain ⟨a,rfl,h⟩ := (footprint_mem D u y).mp hy
    exact line_inside D d a h
  have cov := Residue.cover
    (Residue.regular_convex (p.block_closed d u) (p.block_convex u) (p.block_full d u))
    (show IsClosed (footprint D u) from (footprint_regular D u) ▸ isClosed_closure) inc
  rcases cov.subset ((on_block D d u).subset hu) with m|m
  · exact Or.inr (mem_iUnion.mpr ⟨u,(clip D d u).symm.subset m⟩)
  obtain ⟨a,_,ha⟩ := (footprint_mem D _ _).mp m
  exact Or.inl (mem_iUnion.mpr ⟨a,ha⟩)

theorem regular_region (d : Domain K) :
    closure (interior (region (patches D))) = region (patches D) := by
  have reg (u) : closure (interior (patches D u).R) = (patches D u).R := by
    rw [clip D d]
    exact Residue.regular (p.block_closed d u) (footprint_regular D u)
  refine Subset.antisymm (closure_minimal interior_subset (isClosed_iUnion_of_finite ?_)) ?_
  · intro u
    rw [clip D d]
    exact isClosed_closure
  · exact iUnion_subset fun u => (reg u).symm.subset.trans
      (closure_mono (interior_mono (subset_iUnion (fun l => (patches D l).R) u)))

theorem clear_region (d : Domain K) :
    Disjoint (support (line D)) (interior (region (patches D))) := by
  have reg := Residue.regular_union (fun a => (line D a).body)
    (fun a => (line D a).G.cell.closed) (fun a => (line D a).G.cell.convex)
    (fun a => (line D a).G.full)
  have sub : region (patches D) ⊆ closure ((support (line D))ᶜ) := by
    apply iUnion_subset
    intro u
    rw [clip D d]
    apply closure_mono
    rintro x ⟨hx,miss⟩ h
    obtain ⟨a,m⟩ := mem_iUnion.mp h
    have eq := p.block_private d hx (line_inside D d a m)
    exact miss ((footprint_mem D _ x).mpr ⟨a,eq.symm,m⟩)
  rw [closure_compl] at sub
  have c := interior_mono sub
  rw [interior_compl,show closure (interior (support (line D))) = _ from reg] at c
  exact disjoint_left.mpr fun _ hx hy => c hy hx

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
