import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import W868Draft.CriticalRemainder

namespace W868.EightEdge

open SimpleGraph

private def matrix (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false,e01,e02,e03,e04],
    ![e01,false,e12,e13,e14],
    ![e02,e12,false,e23,e24],
    ![e03,e13,e23,false,e34],
    ![e04,e14,e24,e34,false]]

/-- The 25 partitions of five vertices into three nonempty unlabeled classes,
represented by fixing the first class to 0 and using 1 before 2. -/
private def assignments : List (Fin 5 → Fin 3) := [
  ![0,1,2,0,0],
  ![0,1,2,1,0],
  ![0,1,0,2,0],
  ![0,0,1,2,0],
  ![0,1,1,2,0],
  ![0,1,2,2,0],
  ![0,1,2,0,1],
  ![0,1,2,1,1],
  ![0,1,0,2,1],
  ![0,0,1,2,1],
  ![0,1,1,2,1],
  ![0,1,2,2,1],
  ![0,1,0,0,2],
  ![0,0,1,0,2],
  ![0,1,1,0,2],
  ![0,1,2,0,2],
  ![0,0,0,1,2],
  ![0,1,0,1,2],
  ![0,0,1,1,2],
  ![0,1,1,1,2],
  ![0,1,2,1,2],
  ![0,1,0,2,2],
  ![0,0,1,2,2],
  ![0,1,1,2,2],
  ![0,1,2,2,2]]

private def usesClique (A : Fin 5 → Fin 5 → Bool) (missing : Fin 5) : Bool :=
  (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    decide (x = missing ∨ y = missing ∨ x = y) || A x y

private def proper (A : Fin 5 → Fin 5 → Bool) (c : Fin 5 → Fin 3) : Bool :=
  (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    !(A x y) || decide (c x ≠ c y)

/- Test the 1,024 possible edge sets. The kernel itself evaluates the
closed Boolean test; the resulting choice is either a clique or a colouring. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem small_check : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
    let A := matrix e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    ((List.finRange 5).any (usesClique A) || assignments.any (proper A)) = true := by decide

theorem five_vertices (G : SimpleGraph (Fin 5)) (free : G.CliqueFree 4) : G.Colorable 3 := by
  classical
  let A := matrix (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
  have reflect (x y : Fin 5) : A x y = true ↔ G.Adj x y := by
    fin_cases x <;> fin_cases y <;> simp [A,matrix] <;> exact G.adj_comm _ _
  have result : ((List.finRange 5).any (usesClique A) || assignments.any (proper A)) = true :=
    small_check _ _ _ _ _ _ _ _ _ _
  rcases Bool.or_eq_true_iff.mp result with big | cols
  · obtain ⟨missing,_,test⟩ := List.any_eq_true.mp big
    have all (x y : Fin 5) (hx : x ≠ missing) (hy : y ≠ missing) (ne : x ≠ y) : G.Adj x y := by
      have row := List.all_eq_true.mp test x (List.mem_finRange x)
      have cell := List.all_eq_true.mp row y (List.mem_finRange y)
      apply (reflect x y).mp
      simpa [hx,hy,ne] using cell
    apply False.elim
    apply free (Finset.univ.erase missing)
    refine ⟨?_, by simp⟩
    intro x hx y hy ne
    exact all x y (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1 ne
  · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp cols
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y adj
    have row := List.all_eq_true.mp hc x (List.mem_finRange x)
    have cell := List.all_eq_true.mp row y (List.mem_finRange y)
    simpa [(reflect x y).mpr adj] using cell

/-- This also covers every smaller order by adding isolated vertices. -/
private theorem at_most_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (free : G.CliqueFree 4) (small : Fintype.card V ≤ 5) : G.Colorable 3 := by
  let idx : V ↪ Fin 5 := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb small)
  let copy : G ↪g G.map idx := SimpleGraph.Embedding.map idx G
  apply SimpleGraph.Colorable.of_hom copy.toRelHom
  apply five_vertices
  intro t clique
  obtain ⟨s,hs,_⟩ := (SimpleGraph.isNClique_map_iff (by decide : 1 < 4)).mp clique
  exact free s hs

private theorem small_support {W : Type*} [Fintype W] (H : SimpleGraph W)
    (edges : Nat.card H.edgeSet ≤ 8) (low : ∀ v, 3 ≤ Nat.card (H.neighborSet v)) :
    Fintype.card W ≤ 5 := by
  classical
  have edgeCap : H.edgeFinset.card ≤ 8 := by
    simpa only [Nat.card_eq_fintype_card, H.card_edgeSet] using edges
  have minDeg (v : W) : 3 ≤ H.degree v := by
    simpa only [Nat.card_eq_fintype_card,H.card_neighborSet_eq_degree] using low v
  have sum : (∑ v : W, (3 : ℕ)) ≤ ∑ v : W, H.degree v :=
    Finset.sum_le_sum (fun v _ => minDeg v)
  rw [H.sum_degrees_eq_twice_card_edges] at sum
  have bound : Fintype.card W * 3 ≤ 2 * H.edgeFinset.card := by simpa using sum
  omega

/-- A K₄-free graph with at most eight edges is three-colourable. -/
theorem three_colour_of_eight_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (free : G.CliqueFree 4) (edges : Nat.card G.edgeSet ≤ 8) : G.Colorable 3 := by
  classical
  by_contra bad
  obtain ⟨s,hard,deletions⟩ := W868.CriticalRemainder.exists_critical_remainder_succ G 2 bad
  let H := G.induce (s : Set V)
  let copy : H ↪g G := SimpleGraph.Embedding.induce (s : Set V)
  have cap : Nat.card H.edgeSet ≤ 8 :=
    (Nat.card_le_card_of_injective _ copy.mapEdgeSet.injective).trans edges
  have minDeg (v : s) : 3 ≤ Nat.card (H.neighborSet v) := by
    obtain ⟨_,_,_,d⟩ := deletions v
    exact d
  have subfree : H.CliqueFree 4 := (G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn
  exact hard (at_most_five H subfree (small_support H cap minDeg))

end W868.EightEdge

#print axioms W868.EightEdge.five_vertices

#print axioms W868.EightEdge.three_colour_of_eight_edges
