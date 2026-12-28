import CompleteContacts

namespace PolyHex.Prescribed.Unnumbered.Incidences
open Set Cubical BoundaryQuads Pairing
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {F q H : ℕ} {Q : Grid K F q} (G : Geometric Q H)

open HexSupport CubeExample

theorem different_faces {i j k : Fin H} {f g}
    (a : sideBody (G.mesh.cell i).corner f = part G i ∩ part G j)
    (b : sideBody (G.mesh.cell i).corner g = part G i ∩ part G k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : f ≠ g := by
  intro h
  subst g
  exact jk (neighbor_inj G ij ik (((G.mesh.cell i).facet_iff _).mpr ⟨f,a⟩)
    (a.symm.trans b))

variable (full : Complete G)
include full

/-- At most one cell touches both endpoints of a given contact by facets
    yet misses the contact itself. -/
theorem missed {i j k l : Fin H} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (n : ¬ Meet G i j k) (t : ¬ Meet G i j l) : k = l := by
  obtain ⟨f,a⟩ := ((G.mesh.cell i).facet_iff _).mp (full i j ij)
  obtain ⟨g,b⟩ := ((G.mesh.cell i).facet_iff _).mp (full i k ik)
  obtain ⟨h,c⟩ := ((G.mesh.cell i).facet_iff _).mp (full i l il)
  have fg := different_faces G a b ij ik jk
  have fh := different_faces G a c ij il jl
  have x := not_ne_iff.mp (mt (axis_hit G a b fg).mpr n)
  have y := not_ne_iff.mp (mt (axis_hit G a c fh).mpr t)
  have e := single_opposite _ _ _ x y fg fh
  subst h
  exact neighbor_inj G ik il (full i k ik) (b.symm.trans c)

/-- Three pairwise intersecting facets of a cubical cell have a common point. -/
theorem concurrent {i j k l : Fin H} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (u : Meet G i j k) (v : Meet G i j l) (w : Meet G i k l) :
    ∃ x, x ∈ part G i ∧ x ∈ part G j ∧ x ∈ part G k ∧ x ∈ part G l := by
  obtain ⟨f,a⟩ := ((G.mesh.cell i).facet_iff _).mp (full i j ij)
  obtain ⟨g,b⟩ := ((G.mesh.cell i).facet_iff _).mp (full i k ik)
  obtain ⟨h,c⟩ := ((G.mesh.cell i).facet_iff _).mp (full i l il)
  obtain ⟨P⟩ := (G.mesh.cell i).exists_planes
  obtain ⟨r,d,e,q⟩ := three_axes f g h
    ((axis_hit G a b (different_faces G a b ij ik jk)).mp u)
    ((axis_hit G a c (different_faces G a c ij il jl)).mp v)
    ((axis_hit G b c (different_faces G b c ik il kl)).mp w)
  obtain ⟨x,y⟩ := a.subset ((P.side_iff f r).mpr d)
  exact ⟨_,x,y,(b.subset ((P.side_iff g r).mpr e)).2,(c.subset ((P.side_iff h r).mpr q)).2⟩

theorem triple {i j k l : Fin H} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) : Meet G i j k := by
  by_contra n
  have a : Meet G l i j := by
    by_contra e
    apply kl
    apply missed G full ij ik il jk jl n
    rintro ⟨x,u,v,w⟩
    exact e ⟨x,w,u,v⟩
  have b : Meet G l i k := by
    by_contra e
    apply jl
    apply missed G full ik ij il jk.symm kl
    · rintro ⟨x,u,v,w⟩
      exact n ⟨x,u,w,v⟩
    · rintro ⟨x,u,v,w⟩
      exact e ⟨x,w,u,v⟩
  have c : Meet G l j k := by
    by_contra e
    apply il
    apply missed G full jk ij.symm jl ik.symm kl
    · rintro ⟨x,u,v,w⟩
      exact n ⟨x,w,u,v⟩
    · rintro ⟨x,u,v,w⟩
      exact e ⟨x,w,u,v⟩
  obtain ⟨x,_,u,v,w⟩ := concurrent G full il.symm jl.symm kl.symm ij ik jk a b c
  exact n ⟨x,u,v,w⟩

theorem four_cells {i j k l : Fin H} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ x, x ∈ part G i ∧ x ∈ part G j ∧ x ∈ part G k ∧ x ∈ part G l :=
  concurrent G full ij ik il jk jl kl
    (triple G full ij ik il jk jl kl) (triple G full ij il ik jl jk kl.symm)
    (triple G full ik il ij kl jk.symm jl.symm)

end PolyHex.Prescribed.Unnumbered.Incidences
