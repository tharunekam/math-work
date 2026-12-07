import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.CriticalRemainder

open SimpleGraph

/-- In any colouring proper away from one vertex of a non-colourable graph,
the neighbours of that vertex realize every colour. -/
theorem neighbours_use_every_colour {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (hard : ¬ G.Colorable k) (v : V) (c : V → Fin k)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) :
    ∀ a : Fin k, ∃ y, G.Adj v y ∧ c y = a := by
  classical
  intro a
  by_contra missing
  apply hard
  let d (x : V) := if x = v then a else c x
  refine ⟨SimpleGraph.Coloring.mk d ?_⟩
  intro x y xy
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := xy.ne.symm
    simpa [d,hy] using (show a ≠ c y from fun e => missing ⟨y,xy,e.symm⟩)
  · by_cases hy : y = v
    · subst y
      simpa [d,hx] using (show c x ≠ a from fun e => missing ⟨x,xy.symm,e⟩)
    · simpa [d,hx,hy] using off x y hx hy xy

/-- Choose a smallest induced support which cannot be coloured with a given
positive finite palette. All colours then occur around each deleted vertex. -/
theorem exists_critical_remainder_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (bad : ¬ G.Colorable (k + 1)) :
    ∃ s : Finset V, let H := G.induce (s : Set V)
      (¬ H.Colorable (k + 1)) ∧ ∀ v : s, ∃ c : s → Fin (k + 1),
        (∀ x y, x ≠ v → y ≠ v → H.Adj x y → c x ≠ c y) ∧
        (∀ a : Fin (k + 1), ∃ y, H.Adj v y ∧ c y = a) ∧ (k + 1) ≤ Nat.card (H.neighborSet v) := by
  classical
  let P (n : ℕ) := ∃ t : Finset V, t.card = n ∧ ¬ (G.induce (t : Set V)).Colorable (k + 1)
  have start : ∃ n, P n := by
    refine ⟨_,Finset.univ,rfl,?_⟩
    rintro ⟨c⟩
    apply bad
    let lift (x : V) : (Finset.univ : Finset V) := ⟨x,Finset.mem_univ _⟩
    exact ⟨SimpleGraph.Coloring.mk (fun x => c (lift x)) (fun {x y} he =>
      c.valid (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj (lift x) (lift y) from he))⟩
  obtain ⟨s,size,hard⟩ := Nat.find_spec start
  have small {t : Finset V} (less : t.card < s.card) : (G.induce (t : Set V)).Colorable (k + 1) := by
    by_contra h
    exact Nat.find_min start (less.trans_eq size) ⟨t,rfl,h⟩
  let H := G.induce (s : Set V)
  refine ⟨s,hard,?_⟩
  intro v
  let t := s.erase v.val
  obtain ⟨d⟩ := small (Finset.card_erase_lt_of_mem v.property)
  let c (x : s) : Fin (k + 1) := if hx : x.val ∈ t then d ⟨x.val,hx⟩ else 0
  have member (x : s) (ne : x ≠ v) : x.val ∈ t :=
    Finset.mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),x.property⟩
  have off (x y : s) (nx : x ≠ v) (ny : y ≠ v) (xy : H.Adj x y) : c x ≠ c y := by
    have ex := member x nx
    have ey := member y ny
    simpa [c,ex,ey] using
      d.valid (show (G.induce (t : Set V)).Adj ⟨x.val,ex⟩ ⟨y.val,ey⟩ from xy)
  have all := neighbours_use_every_colour H hard v c off
  let atNeighbour (y : H.neighborSet v) := c y.val
  have onto : Function.Surjective atNeighbour := by
    intro a
    obtain ⟨y,edge,colour⟩ := all a
    exact ⟨⟨y,edge⟩,colour⟩
  refine ⟨c,off,all,?_⟩
  change (k + 1) ≤ Nat.card (H.neighborSet v)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective atNeighbour onto


/-- Every non-four-colourable finite graph has an induced non-four-colourable
support for which each one-vertex deletion has a four-colouring. Its four
colour classes are all represented among the deleted vertex's neighbours. -/
theorem exists_critical_remainder {V : Type*} [Fintype V] (G : SimpleGraph V)
    (bad : ¬ G.Colorable 4) :
    ∃ s : Finset V, let H := G.induce (s : Set V)
      (¬ H.Colorable 4) ∧ ∀ v : s, ∃ c : s → Fin 4,
        (∀ x y, x ≠ v → y ≠ v → H.Adj x y → c x ≠ c y) ∧
        (∀ a : Fin 4, ∃ y, H.Adj v y ∧ c y = a) ∧ 4 ≤ Nat.card (H.neighborSet v) :=
  exists_critical_remainder_succ G 3 bad

end W868.CriticalRemainder

#print axioms W868.CriticalRemainder.exists_critical_remainder_succ
#print axioms W868.CriticalRemainder.exists_critical_remainder


namespace W868.NineEdgeColour

open SimpleGraph
open scoped BigOperators

/-- No clique hypothesis is needed: ten edges are required even to obstruct
an ordinary proper four-colouring of a finite simple graph. -/
theorem four_colour_of_nine_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edges : Nat.card G.edgeSet ≤ 9) : G.Colorable 4 := by
  classical
  by_contra bad
  obtain ⟨s, hard, deletions⟩ := W868.CriticalRemainder.exists_critical_remainder G bad
  let H := G.induce (s : Set V)
  let copy : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have cap : Nat.card H.edgeSet ≤ 9 :=
    (Nat.card_le_card_of_injective _ copy.mapEdgeSet.injective).trans edges
  have edgeCap : H.edgeFinset.card ≤ 9 := by
    simpa only [Nat.card_eq_fintype_card, H.card_edgeSet] using cap
  have minDeg (v : (s : Set V)) : 4 ≤ H.degree v := by
    obtain ⟨_, _, _, d⟩ := deletions v
    change 4 ≤ Nat.card (H.neighborSet v) at d
    rw [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree] at d
    exact d
  have sum : (∑ _ : (s : Set V), (4 : ℕ)) ≤ ∑ v : (s : Set V), H.degree v :=
    Finset.sum_le_sum (fun v _ => minDeg v)
  rw [H.sum_degrees_eq_twice_card_edges] at sum
  have bound : Fintype.card ↥(s : Set V) * 4 ≤ 2 * H.edgeFinset.card := by simpa using sum
  have short : Fintype.card ↥(s : Set V) ≤ 4 := by omega
  let idx : ↥(s : Set V) ↪ Fin 4 := (Fintype.equivFin ↥(s : Set V)).toEmbedding.trans (Fin.castLEEmb short)
  exact hard ⟨SimpleGraph.Coloring.mk idx (fun {x y} xy h => xy.ne (idx.injective h))⟩

/-- Three colours for unordered edges between four vertex colours, by
nonzero difference in the Klein four-group. Diagonal entries are unused. -/
def difference : Fin 4 → Fin 4 → Fin 3 :=
  let r : Vector (Vector (Fin 3) 4) 4 := ⟨#[
    ⟨#[0,0,1,2],rfl⟩, ⟨#[0,0,2,1],rfl⟩,
    ⟨#[1,2,0,0],rfl⟩, ⟨#[2,1,0,0],rfl⟩],rfl⟩
  fun x y => (r.get x).get y

theorem difference_symm : ∀ x y, difference x y = difference y x := by decide

theorem difference_triangle : ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
    difference x y ≠ difference y z ∧ difference y z ≠ difference z x ∧
      difference z x ≠ difference x y := by decide

/-- Every actual triangle, hence every prescribed subfamily, maps to the
three distinct edges of one K₃. The map is symmetric on its endpoints. -/
theorem folds_all_triangles {V : Type*} [Fintype V] (G : SimpleGraph V)
    (edges : Nat.card G.edgeSet ≤ 9) :
    ∃ edge : V → V → Fin 3, (∀ x y, edge x y = edge y x) ∧
      ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
        edge x y ≠ edge y z ∧ edge y z ≠ edge z x ∧ edge z x ≠ edge x y := by
  obtain ⟨c⟩ := four_colour_of_nine_edges G edges
  exact ⟨fun x y => difference (c x) (c y), fun _ _ => difference_symm _ _,
    fun _ _ _ xy yz zx => difference_triangle _ _ _ (c.valid xy) (c.valid yz) (c.valid zx)⟩

end W868.NineEdgeColour

#print axioms W868.NineEdgeColour.four_colour_of_nine_edges
#print axioms W868.NineEdgeColour.difference_symm
#print axioms W868.NineEdgeColour.difference_triangle
#print axioms W868.NineEdgeColour.folds_all_triangles

set_option autoImplicit false
set_option warningAsError true

namespace W868.TriangleRealization

open SimpleGraph

variable {V : Type*}

/-- A triangle is represented by three distinct target edges of a common
target triangle. There is no assumption that labels in different source
triangles have distinct images. -/
def RepresentsFace (G : SimpleGraph V) (A B C : Finset V) : Prop :=
  ∃ t : Finset V, G.IsNClique 3 t ∧ A ∈ t.powersetCard 2 ∧ B ∈ t.powersetCard 2 ∧
    C ∈ t.powersetCard 2 ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C

def RepresentsFive (G : SimpleGraph V) (edge : Fin 5 → Fin 5 → Finset V) : Prop :=
  ∀ i j k, i < j → j < k → RepresentsFace G (edge i j) (edge i k) (edge j k)

/-- Four distinct edges that pairwise belong to common triangles cannot occur
in a K4-free graph. Their endpoints form a clique, and a three-vertex clique
has only three different edges. -/
theorem four_edges_force_clique (G : SimpleGraph V) (e : Fin 4 → Finset V)
    (injective : Function.Injective e)
    (pair : ∀ i j, ∃ t : Finset V, G.IsNClique 3 t ∧
      e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2) : ¬G.CliqueFree 4 := by
  classical
  let U := Finset.univ.biUnion e
  have into (i : Fin 4) : e i ⊆ U := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have clique : G.IsClique (U : Set V) := by
    intro x hx y hy ne
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨t, ht, ei, ej⟩ := pair i j
    exact ht.isClique ((Finset.mem_powersetCard.mp ei).1 hi)
      ((Finset.mem_powersetCard.mp ej).1 hj) ne
  have sub : Finset.univ.image e ⊆ U.powersetCard 2 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, hi, _⟩ := pair i i
    exact Finset.mem_powersetCard.mpr ⟨into i, (Finset.mem_powersetCard.mp hi).2⟩
  have num := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective, Finset.card_univ,
    Fintype.card_fin, Finset.card_powersetCard] at num
  have large : 4 ≤ U.card := by
    by_contra small
    have h : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by omega
    rcases h with h | h | h | h <;> rw [h] at num <;> exact absurd num (by decide)
  obtain ⟨t, subU, card⟩ := Finset.exists_subset_card_eq large
  intro free
  apply free t
  refine ⟨?_, card⟩
  intro x hx y hy ne
  exact clique (subU hx) (subU hy) ne

/-- Even a facewise realization of the ten triangles of K5 forces a K4
in the target. The map on the ten edges can identify disjoint source edges. -/
theorem k5_triangles_force_k4 (G : SimpleGraph V) (edge : Fin 5 → Fin 5 → Finset V)
    (faces : RepresentsFive G edge) : ¬G.CliqueFree 4 := by
  let e (i : Fin 4) := edge 0 i.succ
  have increasing (i j : Fin 4) (hij : i < j) : e i ≠ e j ∧
      ∃ t : Finset V, G.IsNClique 3 t ∧ e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2 := by
    obtain ⟨t, ht, a, b, _, neq, _, _⟩ :=
      faces 0 i.succ j.succ (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hij)
    exact ⟨neq, t, ht, a, b⟩
  have distinct (i j : Fin 4) (hne : i ≠ j) : e i ≠ e j ∧
      ∃ t : Finset V, G.IsNClique 3 t ∧ e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2 := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact increasing i j lt
    · obtain ⟨neq, t, ht, a, b⟩ := increasing j i gt
      exact ⟨neq.symm, t, ht, b, a⟩
  apply four_edges_force_clique G e
  · intro i j same
    exact Classical.byContradiction fun ne => (distinct i j ne).1 same
  · intro i j
    by_cases eq : i = j
    · subst j
      obtain ⟨k, ne⟩ := exists_ne i
      obtain ⟨t, ht, a, _⟩ := (distinct i k ne.symm).2
      exact ⟨t, ht, a, a⟩
    · exact (distinct i j eq).2

end W868.TriangleRealization

#print axioms W868.TriangleRealization.four_edges_force_clique
#print axioms W868.TriangleRealization.k5_triangles_force_k4

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.WidthTwoFive

abbrev Vertex := Fin 5
abbrev Label := Fin 10
abbrev Coord := Fin 7

def labelTable : Vector (Vector Label 5) 5 := ⟨#[
  ⟨#[0, 0, 1, 2, 3], rfl⟩,
  ⟨#[0, 0, 4, 5, 6], rfl⟩,
  ⟨#[1, 4, 0, 7, 8], rfl⟩,
  ⟨#[2, 5, 7, 0, 9], rfl⟩,
  ⟨#[3, 6, 8, 9, 0], rfl⟩], rfl⟩

def label (i j : Vertex) : Label := (labelTable.get i).get j

def roleTable : Vector (Coord × Coord) 10 := ⟨#[
  (0, 4), (2, 6), (5, 6), (0, 3), (0, 5), (3, 6), (1, 6), (0, 1), (4, 6), (0, 2)], rfl⟩

def roles (e : Label) : Coord × Coord := roleTable.get e

def Accepts (p : Coord → Bool) (e : Label) : Prop :=
  p (roles e).1 = false ∧ p (roles e).2 = true

def Adj (p : Coord → Bool) (i j : Vertex) : Prop := i ≠ j ∧ Accepts p (label i j)

def Clash (e f : Label) : Prop := (roles e).1 = (roles f).2 ∨ (roles f).1 = (roles e).2

instance (p : Coord → Bool) (e : Label) : Decidable (Accepts p e) := by
  unfold Accepts
  infer_instance

instance (p : Coord → Bool) (i j : Vertex) : Decidable (Adj p i j) := by
  unfold Adj
  infer_instance

instance (e f : Label) : Decidable (Clash e f) := by
  unfold Clash
  infer_instance

theorem label_symm : ∀ i j, label i j = label j i := by decide

theorem roles_in_order : ∀ e, (roles e).1 < (roles e).2 := by decide

/-- The three required 1-coordinates determine a common assignment for any triangle. -/
def trianglePoint (i j k : Vertex) (q : Coord) : Bool :=
  decide (q = (roles (label i j)).2 ∨ q = (roles (label i k)).2 ∨
    q = (roles (label j k)).2)

theorem all_triangles : ∀ i j k : Vertex, i ≠ j → i ≠ k → j ≠ k →
    Adj (trianglePoint i j k) i j ∧ Adj (trianglePoint i j k) i k ∧
      Adj (trianglePoint i j k) j k := by
  decide

/-- Every quartet contains two opposite edges that demand different values
at the same coordinate.  The order of the four vertices is arbitrary. -/
theorem quartet_clash : ∀ i j k l : Vertex,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    Clash (label i j) (label k l) ∨ Clash (label i k) (label j l) ∨
      Clash (label i l) (label j k) := by
  let test (i j k l : Vertex) : Bool :=
    if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then true
    else decide (Clash (label i j) (label k l) ∨ Clash (label i k) (label j l) ∨
      Clash (label i l) (label j k))
  have checked : ∀ i j k l, test i j k l = true := by decide
  intro i j k l ij ik il jk jl kl
  simpa [test, ij, ik, il, jk, jl, kl] using checked i j k l

theorem clash_excludes {e f : Label} {p : Coord → Bool} (h : Clash e f)
    (he : Accepts p e) (hf : Accepts p f) : False := by
  rcases h with h | h
  · have impossible : false = true := he.1.symm.trans ((congrArg p h).trans hf.2)
    cases impossible
  · have impossible : false = true := hf.1.symm.trans ((congrArg p h).trans he.2)
    cases impossible

/-- This is uniform over all Boolean assignments, not just the ten chosen witnesses. -/
theorem no_four (p : Coord → Bool) (i j k l : Vertex)
    (ij : Adj p i j) (ik : Adj p i k) (il : Adj p i l)
    (jk : Adj p j k) (jl : Adj p j l) (kl : Adj p k l) : False := by
  rcases quartet_clash i j k l ij.1 ik.1 il.1 jk.1 jl.1 kl.1 with h | h | h
  · exact clash_excludes h ij.2 kl.2
  · exact clash_excludes h ik.2 jl.2
  · exact clash_excludes h il.2 jk.2

end W868.WidthTwoFive

#print axioms W868.WidthTwoFive.label_symm
#print axioms W868.WidthTwoFive.roles_in_order
#print axioms W868.WidthTwoFive.all_triangles
#print axioms W868.WidthTwoFive.quartet_clash
#print axioms W868.WidthTwoFive.clash_excludes
#print axioms W868.WidthTwoFive.no_four

set_option autoImplicit false
set_option warningAsError true

namespace W868.WidthTwoMinimum

open SimpleGraph W868.TriangleRealization

/-- Each possible edge prescribes 0 and 1 on two increasing coordinates. -/
structure Template (n m : ℕ) where
  graph : SimpleGraph (Fin n)
  roles : Fin n → Fin n → Fin m × Fin m
  symmetric : ∀ i j, roles i j = roles j i
  ordered : ∀ i j, graph.Adj i j → (roles i j).1 < (roles i j).2

variable {n m : ℕ}

def Template.Active (T : Template n m) (p : Fin m → Bool) (i j : Fin n) : Prop :=
  T.graph.Adj i j ∧ p (T.roles i j).1 = false ∧ p (T.roles i j).2 = true

def Template.AvoidsFour (T : Template n m) : Prop :=
  ∀ p i j k l, T.Active p i j → T.Active p i k → T.Active p i l →
    T.Active p j k → T.Active p j l → T.Active p k l → False

/-- A single target edge map must realize each triangle that is active for
at least one assignment. Distinct source edges may have identical images. -/
def Template.JointlyRealizable (T : Template n m) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (edge : Fin n → Fin n → Finset V),
    G.CliqueFree 4 ∧ (∀ i j, edge i j = edge j i) ∧
    ∀ p i j k, T.Active p i j → T.Active p i k → T.Active p j k →
      RepresentsFace G (edge i j) (edge i k) (edge j k)

def obstructionSizes : Set ℕ :=
  {a | ∃ (n m : ℕ) (T : Template n m),
    Nat.card T.graph.edgeSet = a ∧ T.AvoidsFour ∧ ¬T.JointlyRealizable}

private def side (c : Fin 3) := Finset.univ.erase c

private theorem rainbow_face (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    RepresentsFace (⊤ : SimpleGraph (Fin 3)) (side a) (side b) (side c) := by
  have triangle : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    exact is3Clique_triple_iff.mpr (by decide)
  have mem : ∀ d : Fin 3, side d ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 := by decide
  have inj : ∀ i j : Fin 3, i ≠ j → side i ≠ side j := by decide
  exact ⟨Finset.univ, triangle, mem a, mem b, mem c, inj _ _ ab, inj _ _ ac, inj _ _ bc⟩

theorem nine_edges_realizable (T : Template n m) (h : Nat.card T.graph.edgeSet ≤ 9) :
    T.JointlyRealizable := by
  obtain ⟨f, symm, proper⟩ := W868.NineEdgeColour.folds_all_triangles T.graph h
  have free : (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 := by
    intro t ht
    have le := Finset.card_le_univ t
    rw [Fintype.card_fin, ht.card_eq] at le
    omega
  refine ⟨Fin 3, ⊤, fun i j => side (f i j), free, fun i j => congrArg side (symm i j), ?_⟩
  intro p i j k ij ik jk
  obtain ⟨a, b, c⟩ := proper i j k ij.1 jk.1 ik.1.symm
  rw [symm k i] at b c
  exact rainbow_face _ _ _ c.symm a b.symm

def five : Template 5 7 where
  graph := ⊤
  roles i j := WidthTwoFive.roles (WidthTwoFive.label i j)
  symmetric i j := congrArg WidthTwoFive.roles (WidthTwoFive.label_symm i j)
  ordered i j _ := WidthTwoFive.roles_in_order (WidthTwoFive.label i j)

theorem five_obstructs : five.AvoidsFour ∧ ¬five.JointlyRealizable := by
  refine ⟨WidthTwoFive.no_four, ?_⟩
  rintro ⟨V, G, edge, free, _, realize⟩
  apply k5_triangles_force_k4 G edge _ free
  intro i j k ij jk
  obtain ⟨a, b, c⟩ := WidthTwoFive.all_triangles i j k ij.ne (ij.trans jk).ne jk.ne
  exact realize (WidthTwoFive.trianglePoint i j k) i j k a b c

/-- Exactly ten possible edges are necessary and sufficient for failure of
joint K4-free triangle realization in a finite mixed width-two template. -/
theorem least_obstruction : IsLeast obstructionSizes 10 := by
  constructor
  · refine ⟨5, 7, five, ?_, five_obstructs⟩
    change Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  · rintro a ⟨n, m, T, count, _, obstructs⟩
    by_contra small
    have bound : Nat.card T.graph.edgeSet ≤ 9 := by omega
    exact obstructs (nine_edges_realizable T bound)

end W868.WidthTwoMinimum

#print axioms W868.WidthTwoMinimum.nine_edges_realizable
#print axioms W868.WidthTwoMinimum.five_obstructs
#print axioms W868.WidthTwoMinimum.least_obstruction

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.ThreeCoordinate

open W868.WidthTwoMinimum W868.TriangleRealization SimpleGraph

/-- 0 = spoke, 1 = square edge, 2 = diagonal. Diagonal entries are unused. -/
def tag (i j : Fin 5) : Fin 3 :=
  (![![0,0,0,0,0],![0,0,1,2,1],![0,1,0,1,2],
     ![0,2,1,0,1],![0,1,2,1,0]] : Fin 5 → Fin 5 → Fin 3) i j

def pair (i j : Fin 5) : Fin 3 × Fin 3 :=
  if tag i j = 0 then (0,2) else if tag i j = 1 then (0,1) else (1,2)

def template : Template 5 3 where
  graph := ⊤
  roles := pair
  symmetric := by decide
  ordered := by
    have all : ∀ i j : Fin 5, (pair i j).1 < (pair i j).2 := by decide
    exact fun i j _ => all i j

def point (a b c : Bool) : Fin 3 → Bool := ![a,b,c]

theorem point_ext (p : Fin 3 → Bool) : point (p 0) (p 1) (p 2) = p := by
  funext i
  fin_cases i <;> rfl

instance (p : Fin 3 → Bool) (i j : Fin 5) : Decidable (template.Active p i j) := by
  change Decidable (i ≠ j ∧ p (pair i j).1 = false ∧ p (pair i j).2 = true)
  infer_instance

def edgeBit (p : Fin 3 → Bool) (i j : Fin 5) : Bool := decide (template.Active p i j)

def triBit (p : Fin 3 → Bool) (i j k : Fin 5) : Bool :=
  edgeBit p i j && edgeBit p i k && edgeBit p j k

theorem triBit_iff (p : Fin 3 → Bool) (i j k : Fin 5) :
    triBit p i j k = true ↔ template.Active p i j ∧ template.Active p i k ∧
      template.Active p j k := by
  simp [triBit, edgeBit, Bool.and_eq_true, and_assoc]

/-- No world has a triangle entirely away from vertex zero. -/
theorem leaf_data : ∀ a b c : Bool, ∀ i j k : Fin 5,
    (decide (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0) && triBit (point a b c) i j k) = false := by decide

theorem no_leaf (p : Fin 3 → Bool) {i j k : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ij : template.Active p i j) (ik : template.Active p i k) (jk : template.Active p j k) :
    False := by
  have h := leaf_data (p 0) (p 1) (p 2) i j k
  rw [point_ext] at h
  have on := (triBit_iff p i j k).2 ⟨ij,ik,jk⟩
  simp [hi,hj,hk,on] at h

theorem avoids_four : template.AvoidsFour := by
  intro p i j k l ij ik il jk jl kl
  by_cases hi : i = 0
  · subst i
    exact no_leaf p ij.1.symm ik.1.symm il.1.symm jk jl kl
  by_cases hj : j = 0
  · subst j
    exact no_leaf p hi jk.1.symm jl.1.symm ik il kl
  by_cases hk : k = 0
  · subst k
    exact no_leaf p hi hj kl.1.symm ij il jl
  exact no_leaf p hi hj hk ij ik jk

def starPoint (i j : Fin 5) : Fin 3 → Bool := point false (decide (tag i j = 1)) true

theorem star_data : ∀ i j : Fin 5, (decide (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) &&
    !triBit (starPoint i j) 0 i j) = false := by decide

theorem star_active {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) :
    template.Active (starPoint i j) 0 i ∧ template.Active (starPoint i j) 0 j ∧
      template.Active (starPoint i j) i j := by
  apply (triBit_iff _ _ _ _).1
  have h := star_data i j
  simpa [hi,hj,ne] using h

/-- For increasing vertices, exactly the six triangles through 0 are feasible. -/
theorem compatible_iff {i j k : Fin 5} (ij : i < j) (jk : j < k) :
    (∃ p, template.Active p i j ∧ template.Active p i k ∧ template.Active p j k) ↔ i = 0 := by
  have hj : j ≠ 0 := by omega
  have hk : k ≠ 0 := by omega
  constructor
  · rintro ⟨p,a,b,c⟩
    by_contra h
    exact no_leaf p h hj hk a b c
  · rintro rfl
    exact ⟨starPoint j k,star_active hj hk jk.ne⟩

theorem six_count : (Finset.univ.filter (fun t : Fin 5 × Fin 5 × Fin 5 =>
    t.1 = 0 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card = 6 := by decide

theorem not_jointly_realizable : ¬template.JointlyRealizable := by
  rintro ⟨V,G,edge,free,_,faces⟩
  let e (i : Fin 4) := edge 0 i.succ
  have pairwise (i j : Fin 4) (ne : i ≠ j) : e i ≠ e j ∧
      ∃ t : Finset V, G.IsNClique 3 t ∧ e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2 := by
    have ns : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    obtain ⟨a,b,c⟩ := star_active (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) ns
    obtain ⟨t,ht,mi,mj,_,neq,_,_⟩ := faces _ 0 i.succ j.succ a b c
    exact ⟨neq,t,ht,mi,mj⟩
  apply four_edges_force_clique G e _ _ free
  · intro i j eq
    by_contra ne
    exact (pairwise i j ne).1 eq
  · intro i j
    by_cases eq : i = j
    · subst j
      obtain ⟨k,ne⟩ := exists_ne i
      obtain ⟨t,ht,mi,_⟩ := (pairwise i k ne.symm).2
      exact ⟨t,ht,mi,mi⟩
    · exact (pairwise i j eq).2

end W868.ThreeCoordinate

#print axioms W868.ThreeCoordinate.leaf_data
#print axioms W868.ThreeCoordinate.avoids_four
#print axioms W868.ThreeCoordinate.star_active
#print axioms W868.ThreeCoordinate.compatible_iff
#print axioms W868.ThreeCoordinate.six_count
#print axioms W868.ThreeCoordinate.not_jointly_realizable

set_option autoImplicit false
set_option warningAsError true

namespace W868.ThreeCoordinate
open SimpleGraph W868.WidthTwoMinimum W868.TriangleRealization

theorem own_face {V : Type*} [DecidableEq V] (G : SimpleGraph V) {i j k : V}
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
    RepresentsFace G {i,j} {i,k} {j,k} := by
  let Q : Finset V := {i,j,k}
  have side {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) :
      ({a,b} : Finset V) ∈ Q.powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, by simp [ne]⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · cases h
      exact ha
    · obtain rfl := Finset.mem_singleton.mp h
      exact hb
  have ai : i ∈ Q := by simp [Q]
  have aj : j ∈ Q := by simp [Q]
  have ak : k ∈ Q := by simp [Q]
  refine ⟨Q, is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩, side ai aj ij.ne,
    side ai ak ik.ne, side aj ak jk.ne, ?_, ?_, ?_⟩
  · intro h
    have m : j ∈ ({i,j} : Finset V) := by simp
    rw [h] at m
    simp [ij.ne.symm,jk.ne] at m
  · intro h
    have m : i ∈ ({i,j} : Finset V) := by simp
    rw [h] at m
    simp [ij.ne,ik.ne] at m
  · intro h
    have m : i ∈ ({i,k} : Finset V) := by simp
    rw [h] at m
    simp [ij.ne,ik.ne] at m

theorem realize_of_global_point {n m : ℕ} (T : Template n m) (avoid : T.AvoidsFour)
    (p : Fin m → Bool) (all : ∀ i j, T.graph.Adj i j → T.Active p i j) :
    T.JointlyRealizable := by
  have free : T.graph.CliqueFree 4 := by
    by_contra bad
    obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
    have edge (i j : Fin 4) (ne : i ≠ j) := all (f i) (f j) (f.toHom.map_adj ne)
    exact avoid p (f 0) (f 1) (f 2) (f 3) (edge 0 1 (by decide))
      (edge 0 2 (by decide)) (edge 0 3 (by decide)) (edge 1 2 (by decide))
      (edge 1 3 (by decide)) (edge 2 3 (by decide))
  refine ⟨Fin n,T.graph,fun i j => {i,j},free,fun i j => Finset.pair_comm i j,?_⟩
  exact fun _ _ _ _ a b c => own_face T.graph a.1 b.1 c.1

theorem two_coordinates_realizable {n m : ℕ} (T : Template n m) (size : m ≤ 2)
    (avoid : T.AvoidsFour) : T.JointlyRealizable := by
  let p (q : Fin m) : Bool := decide (q.val ≠ 0)
  apply realize_of_global_point T avoid p
  intro i j ij
  have order := T.ordered i j ij
  have leftBound := (T.roles i j).1.isLt
  have rightBound := (T.roles i j).2.isLt
  have left : (T.roles i j).1.val = 0 := by omega
  have right : (T.roles i j).2.val ≠ 0 := by omega
  exact ⟨ij, by simp [p,left], by simp [p,right]⟩

def dimensionSizes : Set ℕ :=
  {m | ∃ (n : ℕ) (T : Template n m), T.AvoidsFour ∧ ¬T.JointlyRealizable}

theorem least_dimension : IsLeast dimensionSizes 3 := by
  refine ⟨⟨5,template,avoids_four,not_jointly_realizable⟩,?_⟩
  rintro m ⟨n,T,avoid,bad⟩
  by_contra h
  exact bad (two_coordinates_realizable T (by omega) avoid)
end W868.ThreeCoordinate
#print axioms W868.ThreeCoordinate.own_face
#print axioms W868.ThreeCoordinate.two_coordinates_realizable
#print axioms W868.ThreeCoordinate.least_dimension

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiveFace

open scoped BigOperators

variable {X : Type*} [DecidableEq X]

/-- Count pairs (x,t) with x in both the chosen vertex support and the face. -/
theorem sum_incidence (s : Finset X) (R : Finset (Finset X)) :
    (∑ x ∈ s, (R.filter fun t => x ∈ t).card) = ∑ t ∈ R, (t ∩ s).card := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ t ∈ R, if x ∈ t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ t ∈ R, ∑ x ∈ s, if x ∈ t then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      have eq : s.filter (fun x => x ∈ t) = t ∩ s := by ext x; simp [and_comm]
      rw [← eq, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The set of possible active neighbours contributed by faces containing x. -/
def near (s : Finset X) (R : Finset (Finset X)) (x : X) : Finset X :=
  (R.filter fun t => x ∈ t).biUnion fun t => (t ∩ s).erase x

theorem near_bound (s : Finset X) (R : Finset (Finset X)) {x : X} (hx : x ∈ s) (k : ℕ)
    (arity : ∀ t ∈ R, (t ∩ s).card ≤ k+1) :
    (near s R x).card ≤ (R.filter fun t => x ∈ t).card * k := by
  classical
  calc
    _ ≤ ∑ t ∈ R.filter (fun t => x ∈ t), ((t ∩ s).erase x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ R.filter (fun t => x ∈ t), k := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hr, xt⟩ := Finset.mem_filter.mp ht
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨xt, hx⟩)]
      have := arity t hr
      omega
    _ = _ := by simp

/-- A critical shadow on at most five triangles either has at most three
active labels, or all its relevant faces together use at most nine labels. -/
theorem five_face_count (s : Finset X) (R : Finset (Finset X)) (few : R.card ≤ 5)
    (arity : ∀ t ∈ R, t.card = 3) (relevant : ∀ t ∈ R, 2 ≤ (t ∩ s).card)
    (minimum : ∀ x ∈ s, 3 ≤ (near s R x).card) :
    s.card ≤ 3 ∨ (R.biUnion id).card ≤ 9 := by
  classical
  let inside := ∑ t ∈ R, (t ∩ s).card
  let outside := ∑ t ∈ R, (t \ s).card
  have maxIn (t : Finset X) (ht : t ∈ R) : (t ∩ s).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (arity t ht)
  have total : inside + outside = R.card * 3 := by
    dsimp only [inside, outside]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ R, 3 := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (Finset.card_inter_add_card_sdiff t s).trans (arity t ht)
      _ = _ := by simp
  by_cases full : ∃ t ∈ R, (t ∩ s).card = 3
  · right
    have two (x : X) (hx : x ∈ s) : 2 ≤ (R.filter fun t => x ∈ t).card := by
      have lim := near_bound s R hx 2 maxIn
      have deg := minimum x hx
      omega
    have double : s.card * 2 ≤ inside := by
      calc
        _ = ∑ _ ∈ s, 2 := by simp
        _ ≤ ∑ x ∈ s, (R.filter fun t => x ∈ t).card := Finset.sum_le_sum two
        _ = _ := sum_incidence s R
    obtain ⟨t, ht, whole⟩ := full
    have under : outside < R.card := by
      have strict : (∑ u ∈ R, (u \ s).card) < ∑ _ ∈ R, 1 := by
        apply Finset.sum_lt_sum
        · intro u hu
          have eq := Finset.card_inter_add_card_sdiff u s
          have aa := arity u hu
          have rr := relevant u hu
          omega
        · refine ⟨t, ht, ?_⟩
          have eq := Finset.card_inter_add_card_sdiff t s
          have aa := arity t ht
          omega
      change (∑ u ∈ R, (u \ s).card) < R.card
      simpa using strict
    have subset : R.biUnion id ⊆ s ∪ R.biUnion (fun t => t \ s) := by
      intro x hx
      obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp hx
      by_cases xs : x ∈ s
      · exact Finset.mem_union_left _ xs
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_sdiff.mpr ⟨xt, xs⟩⟩)
    have bound : (R.biUnion id).card ≤ s.card + outside :=
      (Finset.card_le_card subset).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    omega
  · left
    have maxTwo (t : Finset X) (ht : t ∈ R) : (t ∩ s).card ≤ 2 := by
      have lim := maxIn t ht
      have ne : (t ∩ s).card ≠ 3 := fun h => full ⟨t, ht, h⟩
      omega
    have three (x : X) (hx : x ∈ s) : 3 ≤ (R.filter fun t => x ∈ t).card := by
      have lim := near_bound s R hx 1 maxTwo
      have deg := minimum x hx
      omega
    have triple : s.card * 3 ≤ inside := by
      calc
        _ = ∑ _ ∈ s, 3 := by simp
        _ ≤ ∑ x ∈ s, (R.filter fun t => x ∈ t).card := Finset.sum_le_sum three
        _ = _ := sum_incidence s R
    have cap : inside ≤ R.card * 2 := by
      calc
        _ ≤ ∑ _ ∈ R, 2 := Finset.sum_le_sum maxTwo
        _ = _ := by simp
    omega

end W868.FiveFace

#print axioms W868.FiveFace.sum_incidence
#print axioms W868.FiveFace.near_bound
#print axioms W868.FiveFace.five_face_count

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiveFace

open SimpleGraph

variable {X : Type*} [DecidableEq X]

def Fold (F : Finset (Finset X)) : Prop :=
  ∃ c : X → Fin 3, ∀ t ∈ F, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x ≠ c y

def shadow (F : Finset (Finset X)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ t ∈ F, x ∈ t ∧ y ∈ t
  symm := ⟨fun _ _ h => by
    obtain ⟨n, t, ht, hx, hy⟩ := h
    exact ⟨n.symm, t, ht, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- This separates the incidence argument from the sole graph-geometric
input: every subfamily using at most nine labels already folds. -/
theorem five_faces_of_nine_labels [Fintype X] (F : Finset (Finset X)) (few : F.card ≤ 5)
    (arity : ∀ t ∈ F, t.card = 3)
    (small : ∀ R ⊆ F, (R.biUnion id).card ≤ 9 → Fold R) : Fold F := by
  classical
  let G := shadow F
  suffices good : G.Colorable 3 by
    obtain ⟨c⟩ := good
    exact ⟨c, fun t ht x hx y hy ne => c.valid ⟨ne, t, ht, hx, hy⟩⟩
  by_contra bad
  obtain ⟨s, hard, deletions⟩ := W868.CriticalRemainder.exists_critical_remainder_succ G 2 bad
  let H := G.induce (s : Set X)
  let R := F.filter fun t => 2 ≤ (t ∩ s).card
  have sub : R ⊆ F := Finset.filter_subset _ _
  have inR {t : Finset X} {x y : X} (ht : t ∈ F) (xs : x ∈ s) (ys : y ∈ s)
      (xt : x ∈ t) (yt : y ∈ t) (ne : x ≠ y) : t ∈ R := by
    exact Finset.mem_filter.mpr ⟨ht, Finset.one_lt_card.mpr
      ⟨x, Finset.mem_inter.mpr ⟨xt, xs⟩, y, Finset.mem_inter.mpr ⟨yt, ys⟩, ne⟩⟩
  have minimum (x : X) (hx : x ∈ s) : 3 ≤ (near s R x).card := by
    let u : (s : Set X) := ⟨x,hx⟩
    obtain ⟨_, _, _, low⟩ := deletions u
    let toLabel (y : H.neighborSet u) : ↥(near s R x) := by
      refine ⟨y.val.val, ?_⟩
      let v : (s : Set X) := y.val
      have edge : G.Adj x v.val := y.property
      obtain ⟨ne, t, ht, xt, vt⟩ := edge
      have hr : t ∈ R := inR ht hx v.property xt vt ne
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨hr,xt⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_inter.mpr ⟨vt, v.property⟩⟩
    have inj : Function.Injective toLabel := by
      intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg (fun q : ↥(near s R x) => q.val) eq))
    have lim := Nat.card_le_card_of_injective toLabel inj
    have bound : Nat.card (H.neighborSet u) ≤ (near s R x).card := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using lim
    exact low.trans bound
  have relevant (t : Finset X) (ht : t ∈ R) : 2 ≤ (t ∩ s).card :=
    (Finset.mem_filter.mp ht).2
  rcases five_face_count s R ((Finset.card_le_card sub).trans few)
      (fun t ht => arity t (sub ht)) relevant minimum with tiny | cap
  · have bound : Fintype.card ↥(s : Set X) ≤ 3 := by simpa using tiny
    let idx : ↥(s : Set X) ↪ Fin 3 :=
      (Fintype.equivFin ↥(s : Set X)).toEmbedding.trans (Fin.castLEEmb bound)
    exact hard ⟨SimpleGraph.Coloring.mk idx (fun {x y} xy h => xy.ne (idx.injective h))⟩
  · obtain ⟨c, proper⟩ := small R sub cap
    apply hard
    refine ⟨SimpleGraph.Coloring.mk (fun x : (s : Set X) => c x.val) ?_⟩
    intro x y xy
    obtain ⟨ne, t, ht, xt, yt⟩ := xy
    exact proper t (inR ht x.property y.property xt yt ne) x.val xt y.val yt ne

end W868.FiveFace

#print axioms W868.FiveFace.five_faces_of_nine_labels

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiveFace

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Actual, nondegenerate graph triangle with labels its three unordered sides. -/
def IsEdgeTriangle (t : Finset (Sym2 V)) : Prop :=
  ∃ x y z : V, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ t = {s(x,y),s(y,z),s(z,x)}

theorem triangle_card {t : Finset (Sym2 V)} (h : IsEdgeTriangle t) : t.card = 3 := by
  obtain ⟨x,y,z,xy,yz,zx,rfl⟩ := h
  have a : s(x,y) ≠ s(y,z) := by grind [Sym2.eq_iff]
  have b : s(x,y) ≠ s(z,x) := by grind [Sym2.eq_iff]
  have c : s(y,z) ≠ s(z,x) := by grind [Sym2.eq_iff]
  simp [a,b,c]

/-- Make a graph from the *union* of all sides; no assumption that the
ambient graph itself has few edges is used. -/
theorem fold_of_nine_sides [Fintype V] (R : Finset (Finset (Sym2 V)))
    (faces : ∀ t ∈ R, IsEdgeTriangle t) (cap : (R.biUnion id).card ≤ 9) : Fold R := by
  classical
  let U := R.biUnion id
  let H := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
  have sub : H.edgeSet ⊆ (U : Set (Sym2 V)) := by
    rw [show H.edgeSet = (U : Set (Sym2 V)) \ Sym2.diagSet from edgeSet_fromEdgeSet _]
    exact fun _ h => h.1
  let into (e : H.edgeSet) : ↥U := ⟨e.val,sub e.property⟩
  have inj : Function.Injective into := fun _ _ h => Subtype.ext (congrArg (fun q : ↥U => q.val) h)
  have lim := Nat.card_le_card_of_injective into inj
  have bounds : Nat.card H.edgeSet ≤ U.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using lim
  obtain ⟨paint, symm, tri⟩ := W868.NineEdgeColour.folds_all_triangles H (bounds.trans cap)
  let col : Sym2 V → Fin 3 := Sym2.lift ⟨paint,symm⟩
  refine ⟨col, ?_⟩
  intro t ht
  obtain ⟨x,y,z,xy,yz,zx,rfl⟩ := faces t ht
  have member {q : Sym2 V} (hq : q ∈ ({s(x,y),s(y,z),s(z,x)} : Finset (Sym2 V))) :
      q ∈ U := Finset.mem_biUnion.mpr ⟨_, ht, hq⟩
  have exy : H.Adj x y := ⟨member (by simp),xy⟩
  have eyz : H.Adj y z := ⟨member (by simp),yz⟩
  have ezx : H.Adj z x := ⟨member (by simp),zx⟩
  obtain ⟨ab,bc,ca⟩ := tri x y z exy eyz ezx
  intro a ha b hb ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | exact ab | exact ab.symm | exact bc | exact bc.symm |
      exact ca | exact ca.symm

/-- The lower half of the sharp six-constraint threshold, uniform over
every finite vertex set and every family of actual graph triangles. -/
theorem five_graph_triangles_fold [Fintype V] (F : Finset (Finset (Sym2 V)))
    (faces : ∀ t ∈ F, IsEdgeTriangle t) (few : F.card ≤ 5) : Fold F := by
  apply five_faces_of_nine_labels F few (fun t ht => triangle_card (faces t ht))
  exact fun R sub cap => fold_of_nine_sides R (fun t ht => faces t (sub ht)) cap

end W868.FiveFace

#print axioms W868.FiveFace.triangle_card
#print axioms W868.FiveFace.fold_of_nine_sides
#print axioms W868.FiveFace.five_graph_triangles_fold

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.ThreeCoordinate
open SimpleGraph W868.WidthTwoMinimum W868.TriangleRealization W868.FiveFace

def footprint {n : ℕ} (i j k : Fin n) : Finset (Sym2 (Fin n)) :=
  {s(i,j),s(j,k),s(k,i)}

def tripleOn {n m : ℕ} (T : Template n m) (q : Fin n × Fin n × Fin n) : Prop :=
  ∃ p, T.Active p q.1 q.2.1 ∧ T.Active p q.1 q.2.2 ∧ T.Active p q.2.1 q.2.2

noncomputable def liveFaces {n m : ℕ} (T : Template n m) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact (Finset.univ.filter (tripleOn T)).image fun q => footprint q.1 q.2.1 q.2.2

theorem mem_live {n m : ℕ} (T : Template n m) (t : Finset (Sym2 (Fin n))) :
    t ∈ liveFaces T ↔ ∃ p i j k, T.Active p i j ∧ T.Active p i k ∧
      T.Active p j k ∧ t = footprint i j k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨i,j,k⟩,hq,e⟩ := Finset.mem_image.mp h
    obtain ⟨p,a,b,c⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨p,i,j,k,a,b,c,e.symm⟩
  · rintro ⟨p,i,j,k,a,b,c,rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,p,a,b,c⟩,rfl⟩

private def targetSide (c : Fin 3) := Finset.univ.erase c

private theorem targetFace (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    RepresentsFace (⊤ : SimpleGraph (Fin 3)) (targetSide a) (targetSide b) (targetSide c) := by
  have triangle : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    exact is3Clique_triple_iff.mpr (by decide)
  have mem : ∀ d : Fin 3, targetSide d ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 := by decide
  have inj : ∀ i j : Fin 3, i ≠ j → targetSide i ≠ targetSide j := by decide
  exact ⟨Finset.univ,triangle,mem a,mem b,mem c,inj _ _ ab,inj _ _ ac,inj _ _ bc⟩

theorem five_compatible_realizable {n m : ℕ} (T : Template n m)
    (few : (liveFaces T).card ≤ 5) : T.JointlyRealizable := by
  have actual (t : Finset (Sym2 (Fin n))) (ht : t ∈ liveFaces T) : IsEdgeTriangle t := by
    obtain ⟨p,i,j,k,a,b,c,rfl⟩ := (mem_live T t).mp ht
    exact ⟨i,j,k,a.1.ne,c.1.ne,b.1.ne.symm,rfl⟩
  obtain ⟨col,proper⟩ := five_graph_triangles_fold (liveFaces T) actual few
  have free : (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 := by
    intro t ht
    have le := Finset.card_le_univ t
    rw [Fintype.card_fin,ht.card_eq] at le
    omega
  refine ⟨Fin 3,⊤,fun i j => targetSide (col s(i,j)),free,
    fun i j => congrArg (fun e => targetSide (col e)) Sym2.eq_swap,?_⟩
  intro p i j k a b c
  have ht := (mem_live T (footprint i j k)).2 ⟨p,i,j,k,a,b,c,rfl⟩
  have ij : i ≠ j := a.1.ne
  have ik : i ≠ k := b.1.ne
  have jk : j ≠ k := c.1.ne
  have mi : s(i,j) ∈ footprint i j k := by simp [footprint]
  have mj : s(i,k) ∈ footprint i j k := by
    rw [show s(i,k) = s(k,i) from Sym2.eq_swap]
    simp [footprint]
  have mk : s(j,k) ∈ footprint i j k := by simp [footprint]
  apply targetFace
  · exact proper _ ht _ mi _ mj (by grind [Sym2.eq_iff])
  · exact proper _ ht _ mi _ mk (by grind [Sym2.eq_iff])
  · exact proper _ ht _ mj _ mk (by grind [Sym2.eq_iff])

def twoWorlds (q : Fin 5 × Fin 5 × Fin 5) : Bool :=
  triBit (point false false true) q.1 q.2.1 q.2.2 ||
  triBit (point false true true) q.1 q.2.1 q.2.2

theorem twoCover : ∀ a b c : Bool, ∀ i j k : Fin 5,
    (triBit (point a b c) i j k && !twoWorlds (i,j,k)) = false := by decide

theorem worlds_iff (q : Fin 5 × Fin 5 × Fin 5) :
    tripleOn template q ↔ twoWorlds q = true := by
  obtain ⟨i,j,k⟩ := q
  constructor
  · rintro ⟨p,a,b,c⟩
    have h := twoCover (p 0) (p 1) (p 2) i j k
    rw [point_ext] at h
    have on := (triBit_iff _ _ _ _).2 ⟨a,b,c⟩
    simpa [on] using h
  · intro h
    simp [twoWorlds] at h
    rcases h with a | b
    · exact ⟨_,(triBit_iff _ _ _ _).1 a⟩
    · exact ⟨_,(triBit_iff _ _ _ _).1 b⟩

def countedFamily : Finset (Finset (Sym2 (Fin 5))) :=
  (Finset.univ.filter (fun q => twoWorlds q = true)).image
    fun q => footprint q.1 q.2.1 q.2.2

theorem count_exact : (liveFaces template).card = 6 := by
  have same : liveFaces template = countedFamily := by
    classical
    unfold liveFaces countedFamily
    ext f
    constructor
    · intro hf
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(worlds_iff q).mp (Finset.mem_filter.mp hq).2⟩,e⟩
    · intro hf
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(worlds_iff q).mpr (Finset.mem_filter.mp hq).2⟩,e⟩
  rw [same]
  decide

def faceSizes : Set ℕ := {a | ∃ (n m : ℕ) (T : Template n m),
  (liveFaces T).card = a ∧ T.AvoidsFour ∧ ¬T.JointlyRealizable}

theorem least_face_count : IsLeast faceSizes 6 := by
  refine ⟨⟨5,3,template,count_exact,avoids_four,not_jointly_realizable⟩,?_⟩
  rintro a ⟨n,m,T,count,_,bad⟩
  by_contra h
  exact bad (five_compatible_realizable T (by omega))

def obstructionProfiles : Set (ℕ × ℕ × ℕ) := {v | ∃ (n m : ℕ) (T : Template n m),
  T.AvoidsFour ∧ ¬T.JointlyRealizable ∧
    v = (Nat.card T.graph.edgeSet, (liveFaces T).card, m)}

theorem least_profile : IsLeast obstructionProfiles (10,6,3) := by
  constructor
  · refine ⟨5,3,template,avoids_four,not_jointly_realizable,?_⟩
    have edges : Nat.card template.graph.edgeSet = 10 := by
      change Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    rw [edges,count_exact]
  · rintro v ⟨n,m,T,avoid,bad,rfl⟩
    exact ⟨W868.WidthTwoMinimum.least_obstruction.2 ⟨n,m,T,rfl,avoid,bad⟩,
      least_face_count.2 ⟨n,m,T,rfl,avoid,bad⟩,
      least_dimension.2 ⟨n,T,avoid,bad⟩⟩

end W868.ThreeCoordinate
#print axioms W868.ThreeCoordinate.five_compatible_realizable
#print axioms W868.ThreeCoordinate.twoCover
#print axioms W868.ThreeCoordinate.count_exact
#print axioms W868.ThreeCoordinate.least_face_count
#print axioms W868.ThreeCoordinate.least_profile
