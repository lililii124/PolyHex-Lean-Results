import DecideHex
namespace PolyHex.Prescribed.Unnumbered.Subdivision
open Set Cubical BoundaryQuads Parity
local infixl:65 " ⊕₂ " => addBit
variable {K : Set X} {B : Finset Tuple} {F q N : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag N)

abbrev Step (N : ℕ) := Fin N × Fin 4 × Fin 4

def edgeValue (φ : X → X → Bool) (u : Step N) :=
  φ (t.vertices u.1 u.2.1) (t.vertices u.1 u.2.2)

/-- A reversed list of consecutive tetrahedron edges in a specified segment.
    Repetitions, degenerate steps and backtracking are allowed. -/
inductive Route (S : Set X) (x : X) : X → List (Step N) → Prop
  | single (i a b) (start : t.vertices i a = x) :
      Route S x (t.vertices i b) [(i,a,b)]
  | more {l} (i a b) (hx : t.vertices i a ∈ S)
      (prior : Route S x (t.vertices i a) l) : Route S x (t.vertices i b) ((i,a,b)::l)

def complex : TetCover N K := ⟨t.vertices,t.independent,t.contact,t.nodup,by
  ext x
  rw [mem_iUnion,t.cover]⟩

theorem common_face (i : Fin N) {S : Set X}
    (extreme : IsExtreme ℝ (Tet (t.vertices i)) S) (ne : S.Nonempty) :
    ∃ a, t.vertices i a ∈ S := by
  obtain ⟨x,hx⟩ := ne
  by_contra no
  have sub : range (t.vertices i) ⊆ Tet (t.vertices i) \ S := by
    rintro _ ⟨k,rfl⟩
    exact ⟨subset_convexHull _ _ (mem_range_self _),fun h => no ⟨_,h⟩⟩
  exact (convexHull_min sub (extreme.convex_diff (convex_convexHull ℝ _)) (extreme.1 hx)).2 hx

theorem exists_route (x y : X) (inside : segment ℝ x y ⊆ K)
    (trace : ∀ i, IsExtreme ℝ (Tet (t.vertices i)) (Tet (t.vertices i) ∩ segment ℝ x y)) :
    ∃ l, Route t (segment ℝ x y) x y l := by
  classical
  let S := segment ℝ x y
  let A i := Tet (t.vertices i)
  let R i := ∃ a, t.vertices i a ∈ S ∧ ∃ l, Route t S x (t.vertices i a) l
  have reach {i} (r : R i) (a) : ∃ l, Route t S x (t.vertices i a) l := by
    obtain ⟨b,m,l,p⟩ := r
    exact ⟨_,.more i b a m p⟩
  have endpt (i) (z) (h : z ∈ S.extremePoints ℝ) (m : z ∈ A i) :
      z ∈ range (t.vertices i) :=
    extremePoints_convexHull_subset ((trace i).extremePoints_subset_extremePoints
      (inter_extremePoints_subset_extremePoints_of_subset inter_subset_right ⟨⟨m,h.1⟩,h⟩))
  let U := ⋃ i : {i // R i}, A i.val
  let V := ⋃ i : {i // ¬ R i}, A i.val
  have closed (i) : IsClosed (A i) := (finite_range _).isCompact_convexHull.isClosed
  have sub : S ⊆ U ∪ V := by
    intro z hz
    obtain ⟨i,hi⟩ := (t.cover z).mp (inside hz)
    by_cases h : R i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  have start : x ∈ S ∩ U := by
    have h : x ∈ S.extremePoints ℝ := segment_endpoint x y
    obtain ⟨i,hi⟩ := (t.cover x).mp (inside h.1)
    obtain ⟨a,e⟩ := endpt i x h hi
    have r : R i := ⟨a,e.symm ▸ h.1,_,.single i a a e⟩
    exact ⟨h.1,mem_iUnion.mpr ⟨⟨i,r⟩,hi⟩⟩
  have h : y ∈ S.extremePoints ℝ := by
    unfold S
    rw [segment_symm]
    exact segment_endpoint y x
  rcases sub h.1 with m|m
  · obtain ⟨i,hi⟩ := mem_iUnion.mp m
    obtain ⟨a,e⟩ := endpt i.val y h hi
    obtain ⟨l,p⟩ := reach i.property a
    exact ⟨l,by rw [e] at p; exact p⟩
  obtain ⟨z,hz,u,v⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜:=ℝ) x y).isPreconnected U V
    (isClosed_iUnion_of_finite (fun i => closed i.val))
    (isClosed_iUnion_of_finite (fun i => closed i.val)) sub ⟨_,start⟩ ⟨_,h.1,m⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp u
  obtain ⟨j,hj⟩ := mem_iUnion.mp v
  obtain ⟨a,⟨_,ma⟩,_,mj⟩ := common_face t i.val ((trace i.val).inter (t.contact i.val j.val))
    ⟨z,⟨hi,hz⟩,hi,hj⟩
  obtain ⟨b,e⟩ := (complex t).vertex_transfer (i:=i.val) (j:=j.val) (mem_range_self a) mj
  change t.vertices j.val b = t.vertices i.val a at e
  obtain ⟨l,p⟩ := reach i.property a
  exact (j.property ⟨b,by rw [e]; exact ma,l,by rw [e]; exact p⟩).elim

def diagX (Q : Grid K F q) (diag : Fin F → Bool) (i : Fin F) :=
  (Q.quad i).v (TetTable.start (diag i))
def diagY (Q : Grid K F q) (diag : Fin F → Bool) (i : Fin F) :=
  (Q.quad i).v (TetTable.start (diag i)+2)

structure Paths where
  outer : Fin q → List (Step N)
  inner : Fin F → List (Step N)
  onOuter : ∀ j, Route t (Q.edge j) (Q.edges j).1 (Q.edges j).2 (outer j)
  onInner : ∀ i, Route t (baseDiagonal (Q.quad i) (diag i)) (diagX Q diag i) (diagY Q diag i) (inner i)

include t in
theorem edge_inside (j) : Q.edge j ⊆ K := by
  obtain ⟨f,_,e⟩ := Q.side j
  exact fun x hx => t.closed.frontier_subset ((Q.skin _).mpr ⟨f,e.1 hx⟩)

include t in
theorem diagonal_inside (i) : baseDiagonal (Q.quad i) (diag i) ⊆ K := by
  have h (j) := ((Q.quad i).corners j).1
  have inK : (Q.quad i).body ⊆ K := fun x hx =>
    t.closed.frontier_subset ((Q.skin _).mpr ⟨i,hx⟩)
  exact ((convex_convexHull ℝ _).segment_subset (h _) (h _)).trans inK

theorem paths : Nonempty (Paths t) := by
  choose a ha using fun j => exists_route t (Q.edges j).1 (Q.edges j).2
    (edge_inside t j) (fun i => t.edge_trace i j)
  choose b hb using fun j => exists_route t (diagX Q diag j) (diagY Q diag j)
    (diagonal_inside t j) (fun i => t.diagonal_trace i j)
  exact ⟨⟨a,b,ha,hb⟩⟩

variable {t} {S : Set X} {φ : X → X → Bool}
  {x y : X} {l : List (Step N)}

theorem route_mark (E : Marking Q) (cv : Convex ℝ S) (inside : S ⊆ K) (hx : x ∈ S)
    (p : Route t S x y l) (hy : y ∈ S) :
    total l (edgeValue t (Marking.edge E)) = Marking.edge E x y := by
  induction p with
  | single i a b e =>
    rw [total,total,edgeValue,e]
    exact (by decide : ∀ a : Bool, a ⊕₂ false = a) _
  | @more l i a b m _ ih =>
    have q := Marking.triangle E cv inside hx m hy
    rw [Around,Marking.symmetric E _ x] at q
    rw [total,edgeValue,ih m]
    exact (by decide : ∀ a b c : Bool, a ⊕₂ b ⊕₂ c = false → b ⊕₂ a = c) _ _ _ q

structure SplitBits (paths : Paths t) (φ : X → X → Bool) : Prop where
  symm : ∀ x y, φ x y = φ y x
  original : ∀ j, total (paths.outer j) (edgeValue t φ) = true
  diagonal : ∀ j, total (paths.inner j) (edgeValue t φ) = false
  triangle : ∀ i a b c, Around φ (t.vertices i a) (t.vertices i b) (t.vertices i c)

theorem split_of_even (ps : Paths t) (h : Singular.EvenBoundaries K Q.edges) :
    ∃ φ, SplitBits ps φ := by
  obtain ⟨E⟩ := Singular.extend_singular h
  refine ⟨Marking.edge E,Marking.symmetric E,?_,?_,?_⟩
  · intro j
    exact (route_mark E (convex_segment _ _) (edge_inside t j) (left_mem_segment _ _ _)
      (ps.onOuter j) (right_mem_segment _ _ _)).trans (E.one j)
  · intro j
    exact (route_mark E (convex_segment _ _) (diagonal_inside t j) (left_mem_segment _ _ _)
      (ps.onInner j) (right_mem_segment _ _ _)).trans (Marking.diagonals_zero E t.closed j _)
  · intro i a b c
    have bound : Tet (t.vertices i) ⊆ K := fun z hz => (t.cover z).mpr ⟨i,hz⟩
    exact Marking.triangle E (convex_convexHull ℝ _) bound (subset_convexHull _ _ (mem_range_self a))
      (subset_convexHull _ _ (mem_range_self b)) (subset_convexHull _ _ (mem_range_self c))

open Singular hiding X

theorem eventual_join {δ : ℝ} {f : X → X → Bool} (pos : 0 < δ)
    (hs : Dyadic.Symmetric f) (hc : Dyadic.ClosedAt f K δ)
    (cv : Convex ℝ S) (inside : S ⊆ K) {a b c} (ha : a ∈ S) (hb : b ∈ S) (h : c ∈ S) :
    ∃ m, ∀ n ≥ m, cost f n (line a c) = cost f n (line b c) ⊕₂ cost f n (line a b) := by
  let σ : Simplex K := ⟨affineTriangle a b c,(continuous_affineTriangle _ _ _).continuousOn,
    fun _ hp => inside (affineTriangle_mem cv ha hb h hp.1 hp.2)⟩
  obtain ⟨m,good⟩ := simplex_eventually σ pos hs hc
  refine ⟨m,fun n hn => ?_⟩
  have rim := good n hn
  have v := affineTriangle_vertices a b c
  change ((cost f n (Singular.side (affineTriangle a b c) Singular.A Singular.B) ⊕₂
    cost f n (Singular.side (affineTriangle a b c) Singular.B Singular.C)) ⊕₂
    cost f n (Singular.side (affineTriangle a b c) Singular.C Singular.A)) = false at rim
  have test : Test (cost f n) := ⟨fun g => cost_congr f n g,cost_rev hs n⟩
  rw [affineTriangle_side,affineTriangle_side,affineTriangle_side,v.1,v.2.1,v.2.2,
    line_test_symmetric test c a] at rim
  exact (by decide : ∀ a b c : Bool, a ⊕₂ b ⊕₂ c = false → c = b ⊕₂ a) _ _ _ rim

theorem route_cost {δ : ℝ} {f : X → X → Bool} (pos : 0 < δ)
    (hs : Dyadic.Symmetric f) (hc : Dyadic.ClosedAt f K δ)
    (v : ∀ i a b n, cost f n (line (t.vertices i a) (t.vertices i b)) =
       φ (t.vertices i a) (t.vertices i b))
    (cv : Convex ℝ S) (inside : S ⊆ K) (hx : x ∈ S)
    (p : Route t S x y l) (hy : y ∈ S) :
    ∃ m, ∀ n ≥ m, cost f n (line x y) = total l (edgeValue t φ) := by
  induction p with
  | single i a b e =>
    refine ⟨0,fun n _ => ?_⟩
    rw [← e,v,total,edgeValue,total]
    exact (by decide : ∀ a : Bool, a = a ⊕₂ false) _
  | @more l i a b m _ ih =>
    obtain ⟨j,hj⟩ := ih m
    obtain ⟨k,hk⟩ := eventual_join pos hs hc cv inside hx m hy
    refine ⟨max j k,fun n hn => ?_⟩
    rw [hk n ((le_max_right _ _).trans hn),v,hj n ((le_max_left _ _).trans hn),total,edgeValue]

theorem common (t : Refined Q diag N) (x) (hx : x ∈ K) :
    ∃ y, ∀ i, x ∈ Tet (t.vertices i) → y ∈ range (t.vertices i) := by
  obtain ⟨i,hi⟩ := (t.cover x).mp hx
  let V : Set X := {z | ∀ j, x ∈ Tet (t.vertices j) → z ∈ Tet (t.vertices j)}
  have ex : IsExtreme ℝ (Tet (t.vertices i)) V := by
    refine ⟨fun _ hy => hy i hi,?_⟩
    intro a ha b hb z hz seg
    have pair (j) (hj : x ∈ Tet (t.vertices j)) :=
      (t.contact i j).2 ha hb ⟨hz i hi,hz j hj⟩ seg
    exact ⟨fun j hj => (pair j hj).1.2,fun j hj => (pair j hj).2.2⟩
  obtain ⟨k,hk⟩ := common_face t i ex ⟨x,fun _ e => e⟩
  exact ⟨_,fun j hj => (complex t).vertex_transfer (i:=i) (j:=j) (mem_range_self k) (hk j hj)⟩

theorem even_of_split {ps : Paths t} (p : SplitBits ps φ) (d : Domain K) :
    EvenBoundaries K Q.edges := by
  have diff (i) {x y} (a : x ∈ range (t.vertices i)) (b : y ∈ range (t.vertices i)) :
      φ (t.vertices i 0) x ⊕₂ φ (t.vertices i 0) y = φ x y := by
    obtain ⟨u,rfl⟩ := a
    obtain ⟨v,rfl⟩ := b
    have h := p.triangle i 0 u v
    rw [Around,p.symm (t.vertices i v) (t.vertices i 0)] at h
    exact (by decide : ∀ a b c : Bool, a ⊕₂ b ⊕₂ c = false → a ⊕₂ c = b) _ _ _ h
  let M : Atlas K (Fin N) :=
    { patch := fun i => Tet (t.vertices i)
      vert := fun i => range (t.vertices i)
      closed := fun _ => (finite_range _).isCompact_convexHull.isClosed
      finite := fun _ => finite_range _
      cover := t.cover
      common := common t
      transfer := fun i j _ hi hj => (complex t).vertex_transfer (i:=i) (j:=j) hi hj
      label := fun i => φ (t.vertices i 0)
      agree := fun i j _ a _ b c e => (diff i a b).trans (diff j c e).symm }
  obtain ⟨δ,pos,f,hs,hc,values⟩ := M.local_cost d.compact
  have v (i a b n) : cost f n (line (t.vertices i a) (t.vertices i b)) =
      φ (t.vertices i a) (t.vertices i b) := by
    have u := mem_range_self (f:=t.vertices i) a
    have w := mem_range_self (f:=t.vertices i) b
    have sub : segment ℝ (t.vertices i a) (t.vertices i b) ⊆ Tet (t.vertices i) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ u) (subset_convexHull ℝ _ w)
    exact (values i _ _ u w sub n).trans (diff i u w)
  have onPath (j) := route_cost pos hs hc v (convex_segment _ _) (edge_inside t j)
    (left_mem_segment _ _ _) (ps.onOuter j) (right_mem_segment _ _ _)
  choose k hk using onPath
  intro z bound
  obtain ⟨chain,h⟩ := bound
  obtain ⟨m,hm⟩ := chain_eventually chain pos hs hc
  let n := m + ∑ j, k j
  have test : Test (cost f n) := ⟨fun g => cost_congr f n g,cost_rev hs n⟩
  have val (j) : cost f n (line (Q.edges j).1 (Q.edges j).2) = true := by
    have le : k j ≤ ∑ j, k j :=
      Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (hk j n (le.trans (Nat.le_add_left _ _))).trans (p.original j)
  have eq := h _ test
  rw [hm n (Nat.le_add_right _ _),funext val,Necessity.dot_ones] at eq
  exact eq.symm

theorem split_iff (ps : Paths t) (d : Domain K) :
    (∃ φ, SplitBits ps φ) ↔ EvenBoundaries K Q.edges :=
  ⟨fun ⟨_,p⟩ => even_of_split p d,split_of_even ps⟩

theorem mesh_iff_split (ps : Paths t) (d : Domain K) (s : Lists Q B) :
    (∃ C, Mesh K B C) ↔ F % 2 = 0 ∧ ∃ φ, SplitBits ps φ := by
  rw [mesh_iff_cycles d s.surface,s.cycles,← Q.conditions_iff_unordered,
    Q.translation d.compact.isClosed,split_iff ps d]

open Elim
variable {v : ℕ}

structure Table (F q N v : ℕ) where
  outer : Fin q → List (Step N)
  inner : Fin F → List (Step N)
  corner : Fin N → Fin 4 → Fin v

namespace Table
open TetTable (count Row rhs index col unitRow)
variable (D : Table F q N v)

def Models (ps : Paths t) : Prop :=
  D.outer = ps.outer ∧ D.inner = ps.inner ∧ ∃ tag : X → Fin v, ∃ pt : Fin v → X,
  ∀ i a, D.corner i a = tag (t.vertices i a) ∧ pt (D.corner i a) = t.vertices i a

theorem encode (ps : Paths t) : ∃ v, ∃ A : Table F q N v, A.Models ps := by
  classical
  let V := range (fun a : Fin N × Fin 4 => t.vertices a.1 a.2)
  letI : Fintype V := (finite_range _).fintype
  let e := Fintype.equivFin V
  let tag : X → Fin (Fintype.card V + 1) := fun x => if h : x ∈ V then (e ⟨x,h⟩).succ else 0
  let pt : Fin (Fintype.card V + 1) → X := Fin.cases 0 (fun j => (e.symm j).val)
  let A : Table F q N (Fintype.card V + 1) :=
    ⟨ps.outer,ps.inner,fun i j => tag (t.vertices i j)⟩
  refine ⟨_,A,rfl,rfl,tag,pt,fun i a => ⟨rfl,?_⟩⟩
  have h : t.vertices i a ∈ V := ⟨(i,a),rfl⟩
  change pt (tag (t.vertices i a)) = _
  simp only [tag,dif_pos h,pt,Fin.cases_succ,Equiv.symm_apply_apply]

def step (a : Fin v → Fin v → Bool) (u : Step N) :=
  a (D.corner u.1 u.2.1) (D.corner u.1 u.2.2)

def pathRow (l : List (Step N)) (k : Fin (v*v)) : Bool :=
  total l (D.step fun a b => unitRow a b k)

theorem dot_path (p : Bits (v*v)) (l : List (Step N)) :
    dot (D.pathRow l) p = total l (D.step fun a b => p (col a b)) := by
  induction l with
  | nil => exact TriangleSystem.dot_zero p
  | cons u l ih =>
    have e : D.pathRow (u::l) = fun k =>
        unitRow (D.corner u.1 u.2.1) (D.corner u.1 u.2.2) k ⊕₂ D.pathRow l k := rfl
    rw [e,TriangleSystem.dot_add,ih,unitRow,TriangleSystem.dot_point]
    rfl

def matrixRow : Row F q N → Bits (v*v)
  | .inl j => D.pathRow (D.outer j)
  | .inr (.inl j) => D.pathRow (D.inner j)
  | .inr (.inr (i,a,b,c)) =>
    let r := D.corner i
    fun k => unitRow (r a) (r b) k ⊕₂ unitRow (r b) (r c) k ⊕₂ unitRow (r c) (r a) k

def matrix : Mat (count F q N) (v*v) := tab fun i => tab (D.matrixRow (index.symm i))
def check : Bool := (F % 2 == 0) && feasible D.matrix (rhs (F:=F) (q:=q) (N:=N))

theorem solve {ps : Paths t} (model : D.Models ps) :
    Solvable D.matrix (rhs (F:=F) (q:=q) (N:=N)) ↔ ∃ φ, SplitBits ps φ := by
  obtain ⟨o,k,tag,pt,b⟩ := model
  have eq (p : Bits (v*v)) (φ : X → X → Bool)
      (rep : ∀ i a j d, p (col (D.corner i a) (D.corner j d)) = φ (t.vertices i a) (t.vertices j d)) :
      D.step (fun a b => p (col a b)) = edgeValue t φ :=
    funext fun _ => rep _ _ _ _
  unfold Solvable
  simp only [matrix,rhs,tab_eq]
  constructor
  · rintro ⟨p,h⟩
    let g := fun x y => p (col (tag x) (tag y))
    have e := eq p g (by intro i a j d; rw [(b i a).1,(b j d).1])
    have row (r : Row F q N) : dot (D.matrixRow r) p = r.isLeft := by
      simpa only [Equiv.symm_apply_apply] using h (index r)
    refine ⟨g,fun _ _ => congrArg p (TetTable.swap _ _),?_,?_,?_⟩
    · intro j
      simpa only [matrixRow,dot_path,o,e] using row (.inl j)
    · intro j
      simpa only [matrixRow,dot_path,k,e] using row (.inr (.inl j))
    · intro i a d r
      have v := row (.inr (.inr (i,a,d,r)))
      simp only [matrixRow,unitRow,TriangleSystem.dot_add,TriangleSystem.dot_point,
        (b i a).1,(b i d).1,(b i r).1] at v
      exact v
  · rintro ⟨φ,g⟩
    let p : Bits (v*v) := fun i => φ (pt ((finProdFinEquiv (m:=v) (n:=v)).symm i).1)
      (pt ((finProdFinEquiv (m:=v) (n:=v)).symm i).2)
    have rep (i a j d) : p (col (D.corner i a) (D.corner j d)) = φ (t.vertices i a) (t.vertices j d) := by
      simp only [p,col,Equiv.symm_apply_apply]
      rcases le_total (D.corner i a) (D.corner j d) with r|r
      · rw [min_eq_left r,max_eq_right r,(b i a).2,(b j d).2]
      · rw [min_eq_right r,max_eq_left r,(b i a).2,(b j d).2,g.symm]
    refine ⟨p,fun i => ?_⟩
    generalize index.symm i = r
    rcases r with j|j|⟨i,a,d,r⟩
    · simpa only [matrixRow,dot_path,o,eq p φ rep] using g.original j
    · simpa only [matrixRow,dot_path,k,eq p φ rep] using g.diagonal j
    · simp only [matrixRow,unitRow,TriangleSystem.dot_add,TriangleSystem.dot_point,rep]
      exact g.triangle i a d r

theorem decide_refined {ps : Paths t} (model : D.Models ps) (d : Domain K) (L : Lists Q B) :
    D.check = true ↔ ∃ C, Mesh K B C := by
  rw [check,Bool.and_eq_true,beq_iff_eq,feasible_iff,D.solve model,mesh_iff_split ps d L]
end Table

/-- An intermediate object. None of the original geometric data is replaced by a truth value. -/
structure Pack where
  faces : ℕ
  sides : ℕ
  cells : ℕ
  points : ℕ
  table : Table faces sides cells points

def Pack.Realizes (D : Pack) (K : Set X) (B : Finset Tuple) : Prop :=
  ∃ G : Grid K D.faces D.sides, Lists G B ∧
    ∃ δ : Fin D.faces → Bool, ∃ u : Refined G δ D.cells,
      ∃ ps : Paths u, D.table.Models ps

def Builds (build : HexInput → Pack) : Prop :=
  ∀ w K B, Represents w K B → (build w).Realizes K B

def runWith (build : HexInput → Pack) (w : HexInput) : Bool := (build w).table.check

theorem available {w} (a : Represents w K B) : ∃ D : Pack, D.Realizes K B := by
  obtain ⟨q,G,l⟩ := a.2.1.grid
  obtain ⟨N,r,_⟩ := fixed_boundary a.1 G (fun _ => false)
  obtain ⟨ps⟩ := paths r.toRefined
  obtain ⟨v,D,h⟩ := Table.encode ps
  exact ⟨⟨B.card,q,N,v,D⟩,G,l,_,r.toRefined,ps,h⟩

theorem correct_with {build : HexInput → Pack} (ok : Builds build) : Decides (runWith build) := by
  intro w K B a
  obtain ⟨G,l,δ,u,ps,h⟩ := ok w K B a
  exact (build w).table.decide_refined h a.1 l
end PolyHex.Prescribed.Unnumbered.Subdivision
