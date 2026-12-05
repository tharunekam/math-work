import Mathlib

open Finset SimpleGraph

namespace W64.PairPalette

/-- The simple graph whose edges are the two-point supports in P. -/
def pairGraph {n : ℕ} (P : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ {u,v} ∈ P
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [Finset.pair_comm v u] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- On a forest edge directed away from a component root, the closer
endpoint is the penultimate vertex of the path to the farther endpoint. -/
private theorem nearer_is_penultimate {V : Type*} {G : SimpleGraph V} (forest : G.IsAcyclic)
    {r u v : V} (adjacent : G.Adj u v) (reach : G.Reachable r u)
    {q : G.Walk r v} (qPath : q.IsPath) (qLength : q.length = G.dist r v)
    (closer : G.dist r u < G.dist r v) : u = q.penultimate := by
  obtain ⟨p,hp,length⟩ := reach.exists_path_of_dist
  apply forest.eq_penultimate_of_adj_end qPath adjacent.symm
  by_contra missing
  have vInP := forest.mem_support_of_ne_mem_support_of_adj_of_isPath hp qPath adjacent missing
  have longer := congrArg SimpleGraph.Walk.length (forest.path_concat qPath hp adjacent.symm vInP)
  rw [SimpleGraph.Walk.length_concat] at longer
  omega

/-- Orient each pair away from its connected component's chosen root.
Distances strictly increase, and no vertex is the head of two distinct
edges because its path from the root has a unique penultimate vertex. -/
theorem orient_pair_forest {n : ℕ} (P : Finset (Finset (Fin n))) (positive : 0 < n)
    (pair : ∀ a ∈ P, a.card = 2) (forest : (pairGraph P).IsAcyclic) :
    ∃ (tail head : Finset (Fin n) → Fin n) (level : Fin n → ℕ),
      (∀ a ∈ P, a = {tail a,head a}) ∧ (∀ a ∈ P, level (tail a) < level (head a)) ∧
        Set.InjOn head (P : Set (Finset (Fin n))) := by
  classical
  let G := pairGraph P
  let root (v : Fin n) := (G.connectedComponentMk v).nonempty_supp.some
  let level (v : Fin n) := G.dist (root v) v
  have reach (v : Fin n) : G.Reachable (root v) v :=
    ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
  have same {u v : Fin n} (adj : G.Adj u v) : root u = root v :=
    congrArg (fun C : G.ConnectedComponent => C.nonempty_supp.some) (ConnectedComponent.sound adj.reachable)
  have unique {u v w : Fin n} (uw : G.Adj u w) (vw : G.Adj v w)
      (du : level u < level w) (dv : level v < level w) : u = v := by
    obtain ⟨q,hq,nq⟩ := (reach w).exists_path_of_dist
    have nearU : G.dist (root w) u < G.dist (root w) w := by simpa only [level, same uw] using du
    have nearV : G.dist (root w) v < G.dist (root w) w := by simpa only [level, same vw] using dv
    have hu := nearer_is_penultimate forest uw ((reach w).trans uw.symm.reachable) hq nq nearU
    have hv := nearer_is_penultimate forest vw ((reach w).trans vw.symm.reachable) hq nq nearV
    exact hu.trans hv.symm
  have orient (a : Finset (Fin n)) (ha : a ∈ P) :
      ∃ e : Fin n × Fin n, a = {e.1,e.2} ∧ G.Adj e.1 e.2 ∧ level e.1 < level e.2 := by
    obtain ⟨u,v,ne,eqn⟩ := card_eq_two.mp (pair a ha)
    have adj : G.Adj u v := ⟨ne, eqn ▸ ha⟩
    have different : level u ≠ level v := by
      change G.dist (root u) u ≠ G.dist (root v) v
      rw [← same adj]
      exact forest.dist_ne_of_adj adj (reach u)
    by_cases forward : level u < level v
    · exact ⟨(u,v),eqn,adj,forward⟩
    · exact ⟨(v,u),eqn.trans (Finset.pair_comm u v),adj.symm,by change level v < level u; omega⟩
  let ends (a : Finset (Fin n)) := if h : a ∈ P then (orient a h).choose else
    ((⟨0,positive⟩ : Fin n), (⟨0,positive⟩ : Fin n))
  have spec (a : Finset (Fin n)) (ha : a ∈ P) :
      a = {(ends a).1,(ends a).2} ∧ G.Adj (ends a).1 (ends a).2 ∧
        level (ends a).1 < level (ends a).2 := by
    simpa only [ends, dif_pos ha] using (orient a ha).choose_spec
  refine ⟨fun a => (ends a).1, fun a => (ends a).2, level,
    fun a ha => (spec a ha).1, fun a ha => (spec a ha).2.2, ?_⟩
  intro a ha b hb eqn
  change (ends a).2 = (ends b).2 at eqn
  have aAdj := (spec a ha).2.1
  have aLt := (spec a ha).2.2
  rw [eqn] at aAdj aLt
  have first := unique aAdj (spec b hb).2.1 aLt (spec b hb).2.2
  calc
    a = {(ends a).1,(ends a).2} := (spec a ha).1
    _ = {(ends b).1,(ends b).2} := by rw [first,eqn]
    _ = b := (spec b hb).1.symm

end W64.PairPalette
