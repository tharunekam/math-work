import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace W402.RootBalls

open SimpleGraph

/-- A closed ball for the natural-valued distance on a finite connected graph. -/
noncomputable def vertices {V : Type u} [Fintype V] (G : SimpleGraph V) (a : V) (r : Nat) : Finset V := by
  classical exact Finset.univ.filter (fun v => G.dist a v ≤ r)

theorem mem_vertices {V : Type u} [Fintype V] {G : SimpleGraph V} {a v : V} {r : Nat} :
    v ∈ vertices G a r ↔ G.dist a v ≤ r := by
  classical simp [vertices]

/-- Centers farther apart than the sum of the radii have disjoint closed balls. -/
theorem separated {V : Type u} [Fintype V] {G : SimpleGraph V} (connected : G.Connected)
    {a b : V} {r s : Nat} (apart : r+s < G.dist a b) :
    Disjoint (vertices G a r) (vertices G b s) := by
  refine Finset.disjoint_left.mpr ?_
  intro x inA inB
  have first := mem_vertices.mp inA
  have second := mem_vertices.mp inB
  have triangle : G.dist a b ≤ G.dist a x + G.dist x b := connected.dist_triangle
  rw [show G.dist x b = G.dist b x from SimpleGraph.dist_comm] at triangle
  omega

theorem packing {V : Type u} [Fintype V] {G : SimpleGraph V} (connected : G.Connected)
    {a b : V} {r s : Nat} (apart : r+s < G.dist a b) :
    (vertices G a r).card + (vertices G b s).card ≤ Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (separated connected apart)]
  exact Finset.card_le_univ _

theorem neighbor_inside {V : Type u} [Fintype V] {G : SimpleGraph V} (connected : G.Connected)
    {a u v : V} {r : Nat} (inner : G.dist a u < r) (edge : G.Adj u v) :
    v ∈ vertices G a r := by
  apply mem_vertices.mpr
  have triangle : G.dist a v ≤ G.dist a u + G.dist u v := connected.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge] at triangle
  omega

theorem interior_neighbors {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (a u : V) (r : Nat) (inner : G.dist a u < r) :
    ((vertices G a r).filter (G.Adj u)).card = G.degree u := by
  have same : (vertices G a r).filter (G.Adj u) = G.neighborFinset u := by
    ext v
    constructor
    · intro h
      exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h).2
    · intro h
      have edge := (G.mem_neighborFinset _ _).mp h
      exact Finset.mem_filter.mpr ⟨neighbor_inside connected inner edge, edge⟩
  rw [same]
  exact G.card_neighborFinset_eq_degree u

theorem ordinary_interior {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (a b u : V) (r : Nat) (outside : r ≤ G.dist a b)
    (inner : G.dist a u < r) (notRoot : u ≠ a)
    (ordinary : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x) :
    3 ≤ ((vertices G a r).filter (G.Adj u)).card := by
  rw [interior_neighbors G connected a u r inner]
  apply ordinary u notRoot
  intro equal
  subst u
  omega

theorem degree_two_first_ball {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) (degree : G.degree a = 2) :
    3 ≤ (vertices G a 1).card := by
  classical
  have inc : insert a (G.neighborFinset a) ⊆ vertices G a 1 := by
    intro v member
    rcases Finset.mem_insert.mp member with rfl | old
    · apply mem_vertices.mpr
      simp
    · have edge := (G.mem_neighborFinset _ _).mp old
      exact mem_vertices.mpr (SimpleGraph.dist_eq_one_iff_adj.mpr edge).le
  have bound := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
    G.card_neighborFinset_eq_degree, degree] at bound
  exact bound

theorem dist_le_eight {V : Type u} [Fintype V] {G : SimpleGraph V} (connected : G.Connected)
    {a b : V} (cap : Fintype.card V ≤ 21) (left : 11 ≤ (vertices G a 4).card)
    (right : 11 ≤ (vertices G b 4).card) : G.dist a b ≤ 8 := by
  apply Nat.le_of_not_lt
  intro contrary
  have size := packing connected (a:=a) (b:=b) (r:=4) (s:=4) contrary
  omega

theorem dist_le_seven {V : Type u} [Fintype V] {G : SimpleGraph V} (connected : G.Connected)
    {a b : V} (cap : Fintype.card V ≤ 21) (left : 19 ≤ (vertices G a 6).card)
    (right : 3 ≤ (vertices G b 1).card) : G.dist a b ≤ 7 := by
  apply Nat.le_of_not_lt
  intro contrary
  have size := packing connected (a:=a) (b:=b) (r:=6) (s:=1) contrary
  omega

end W402.RootBalls
#print axioms W402.RootBalls.mem_vertices
#print axioms W402.RootBalls.separated
#print axioms W402.RootBalls.packing
#print axioms W402.RootBalls.dist_le_eight
#print axioms W402.RootBalls.dist_le_seven
#print axioms W402.RootBalls.neighbor_inside
#print axioms W402.RootBalls.interior_neighbors
#print axioms W402.RootBalls.ordinary_interior
#print axioms W402.RootBalls.degree_two_first_ball
