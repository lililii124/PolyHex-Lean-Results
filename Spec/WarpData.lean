import Bicuboid

namespace PolyHex.Prescribed.Unnumbered.Warp
open Set Cubical BoundaryQuads
noncomputable section
set_option maxHeartbeats 3200000

/-- The 12 input points of relay/warped.json at 27a9404, ordered by layers.
    Original indices [3,2,1,0], [9,8,10,11], [4,5,6,7]. No mesh is supplied. -/
def pts : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![-1,-4,-2],![5,-6,-2],![1,4,-2],![-5,6,-2]],![![-13,-13,1],![13,-13,-1],![13,13,1],![-13,13,-1]],![![-8,-11,2],![1,-10,2],![8,11,2],![-1,10,2]]]

def v (u : RingVertex) : X := fun j => (pts u.1 u.2 j : ℝ)
def num : Panel → Fin 10
  | .inl i => ⟨i.val,by omega⟩
  | .inr (i,j) => ⟨2+4*i.val+j.val,by omega⟩

def panel : Fin 10 → Panel :=
  ![.inl 0,.inl 1,.inr (0,0),.inr (0,1),.inr (0,2),.inr (0,3),
    .inr (1,0),.inr (1,1),.inr (1,2),.inr (1,3)]
def w (f : Fin 10) (j : Fin 4) := panelVertex (panel f) j
def quad (f : Fin 10) : Tuple := fun j => v (w f j)
def planes : Fin 10 → Fin 4 → ℤ :=
  ![![0,0,1,-2],![0,0,-1,-2],![1,3,13,-39],![-5,-2,26,-65],![-1,-3,13,-39],![5,2,26,-65],![-1,9,-13,-117],![-3,1,-13,-39],![1,-9,-13,-117],![3,-1,-13,-39]]
def nextFace : Fin 10 → Fin 4 → Fin 10 :=
  ![![2,3,4,5],![6,7,8,9],![0,3,6,5],![0,4,7,2],![0,5,8,3],![0,2,9,4],![2,7,1,9],![3,8,1,6],![4,9,1,7],![5,6,1,8]]
def L (i : Fin 10) : X →ₗ[ℝ] ℝ :=
  { toFun := fun x => (planes i 0 : ℝ) * x 0 + (planes i 1 : ℝ) * x 1 + (planes i 2 : ℝ) * x 2
    map_add' := fun x y => by simp only [Pi.add_apply]; ring
    map_smul' := fun a x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
def rhs (i : Fin 10) := (planes i 3 : ℝ)
def solid := PlaneCut.cell L rhs (fun _ => true)
def skin : Finset Tuple := by classical exact Finset.univ.image quad
def score (i : Fin 10) (u : RingVertex) :=
  planes i 0 * pts u.1 u.2 0 + planes i 1 * pts u.1 u.2 1 + planes i 2 * pts u.1 u.2 2

theorem eval (i : Fin 10) (x : X) : L i x =
    (planes i 0 : ℝ) * x 0 + (planes i 1 : ℝ) * x 1 + (planes i 2 : ℝ) * x 2 := rfl

theorem pl0 : planes 0 = ![0,0,1,-2] := rfl
theorem pl1 : planes 1 = ![0,0,-1,-2] := rfl
theorem pl2 : planes 2 = ![1,3,13,-39] := rfl
theorem pl3 : planes 3 = ![-5,-2,26,-65] := rfl
theorem pl4 : planes 4 = ![-1,-3,13,-39] := rfl
theorem pl5 : planes 5 = ![5,2,26,-65] := rfl
theorem pl6 : planes 6 = ![-1,9,-13,-117] := rfl
theorem pl7 : planes 7 = ![-3,1,-13,-39] := rfl
theorem pl8 : planes 8 = ![1,-9,-13,-117] := rfl
theorem pl9 : planes 9 = ![3,-1,-13,-39] := rfl

theorem at_v (i : Fin 10) (u : RingVertex) : L i (v u) = (score i u : ℝ) := by
  simp [eval,score,v]

theorem below : ∀ i : Fin 10, planes i 3 < 0 := by decide
theorem onFace : ∀ f j, score f (w f j) = planes f 3 := by decide
theorem weak : ∀ i u, planes i 3 ≤ score i u := by decide
theorem off : ∀ i f, i ≠ f → ∃ j, planes i 3 < score i (w f j) := by decide
theorem strict_edges : ∀ f j, let i := nextFace f j
    score i (w f j) = planes i 3 ∧ score i (w f (j+1)) = planes i 3 ∧
    ∀ k, k ≠ j → k ≠ j+1 → planes i 3 < score i (w f k) := by decide

theorem tight (f j) : L f (quad f j) = rhs f := by rw [quad,at_v,onFace]; rfl

theorem nz (i) : L i ≠ 0 := by
  intro h
  have a := tight i 0
  have b : rhs i < 0 := by unfold rhs; exact_mod_cast below i
  rw [h,LinearMap.zero_apply] at a
  exact b.ne a.symm

theorem strict (f) : StrictPlanar (quad f) := by
  refine ⟨⟨L f,nz f,fun j => (tight f j).trans (tight f 0).symm⟩,?_⟩
  intro j
  obtain ⟨a,b,c⟩ := strict_edges f j
  refine ⟨L (nextFace f j),rhs (nextFace f j),?_,?_,?_⟩
  · rw [quad,at_v,a]; rfl
  · rw [quad,at_v,b]; rfl
  · intro k u t
    rw [quad,at_v,rhs]
    exact Int.cast_lt.mpr (c k u t)

theorem inj : Function.Injective v := by
  intro u t e
  have test : ∀ u t : RingVertex, (∀ j, pts u.1 u.2 j = pts t.1 t.2 j) → u = t := by decide
  apply test u t
  intro j
  have h : (pts u.1 u.2 j : ℝ) = (pts t.1 t.2 j : ℝ) := congrFun e j
  exact_mod_cast h

theorem independent : AffineIndependent ℝ (fun j : Fin 4 => v (1,j)) := by
  let p := fun j : Fin 4 => v (1,j)
  have hi : LinearIndependent ℝ (fun j => RealWeights.lift (p j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro u h
    rw [Fin.sum_univ_four] at h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    have d := congrFun h 3
    change u 0 * ((-13 : ℤ) : ℝ) + u 1 * ((13 : ℤ) : ℝ) + u 2 * ((13 : ℤ) : ℝ) + u 3 * ((-13 : ℤ) : ℝ) = 0 at a
    change u 0 * ((-13 : ℤ) : ℝ) + u 1 * ((-13 : ℤ) : ℝ) + u 2 * ((13 : ℤ) : ℝ) + u 3 * ((13 : ℤ) : ℝ) = 0 at b
    change u 0 * ((1 : ℤ) : ℝ) + u 1 * ((-1 : ℤ) : ℝ) + u 2 * ((1 : ℤ) : ℝ) + u 3 * ((-1 : ℤ) : ℝ) = 0 at c
    change u 0 * 1 + u 1 * 1 + u 2 * 1 + u 3 * 1 = 0 at d
    norm_num at a b c d
    intro k
    fin_cases k <;> simp <;> linarith only [a,b,c,d]
  apply affineIndependent_iff.mpr
  intro s u sum zero
  apply linearIndependent_iff'.mp hi s u
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change (∑ i ∈ s, u i • RealWeights.lift (p i)) 3 = 0
    simpa only [Finset.sum_apply,Pi.smul_apply,RealWeights.lift_last,smul_eq_mul,mul_one] using sum
  · simpa only [p,Finset.sum_apply,Pi.smul_apply,RealWeights.lift_coord,Pi.zero_apply]
      using congrFun zero i
end
end PolyHex.Prescribed.Unnumbered.Warp
