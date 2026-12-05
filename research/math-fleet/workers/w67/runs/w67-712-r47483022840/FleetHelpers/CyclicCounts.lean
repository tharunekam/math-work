import FleetHelpers.Tripartite

/-! Explicit finite witnesses for Turán's cyclic three-part construction. -/

namespace FleetHelpers.CyclicCounts

open FleetHelpers.Tripartite

/-- An ordered presentation of an unordered triple. -/
def vertices {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

/-- Any list of accepted, vertex-distinct triples certifies a lower bound.
Taking the cardinality of the edge family handles repetitions in the list. -/
theorem listed_triples_le {n : ℕ} (χ : Fin n → Fin 3) (ts : List (Fin n × Fin n × Fin n))
    (ok : ∀ t ∈ ts, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      cyclicTriple (χ t.1) (χ t.2.1) (χ t.2.2) = true) :
    (ts.map vertices).toFinset.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  refine le_trans (Finset.card_le_card ?_) (cyclicEdges_card_le n χ)
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  obtain ⟨hab, hac, hbc, h⟩ := ok t ht
  exact (triple_mem_iff χ hab hac hbc).2 h

/-- Four vertices of colour zero, three of colour one, three of colour two. -/
def colourTen (x : Fin 10) : Fin 3 :=
  if x.val < 4 then 0 else if x.val < 7 then 1 else 2

/-- All accepted triples of the (4,3,3) cyclic construction in increasing order. -/
def triplesTen : List (Fin 10 × Fin 10 × Fin 10) := [
  (0,1,4), (0,1,5), (0,1,6), (0,2,4), (0,2,5), (0,2,6), (0,3,4),
  (0,3,5), (0,3,6), (0,4,7), (0,4,8), (0,4,9), (0,5,7), (0,5,8),
  (0,5,9), (0,6,7), (0,6,8), (0,6,9), (0,7,8), (0,7,9), (0,8,9),
  (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5), (1,3,6), (1,4,7),
  (1,4,8), (1,4,9), (1,5,7), (1,5,8), (1,5,9), (1,6,7), (1,6,8),
  (1,6,9), (1,7,8), (1,7,9), (1,8,9), (2,3,4), (2,3,5), (2,3,6),
  (2,4,7), (2,4,8), (2,4,9), (2,5,7), (2,5,8), (2,5,9), (2,6,7),
  (2,6,8), (2,6,9), (2,7,8), (2,7,9), (2,8,9), (3,4,7), (3,4,8),
  (3,4,9), (3,5,7), (3,5,8), (3,5,9), (3,6,7), (3,6,8), (3,6,9),
  (3,7,8), (3,7,9), (3,8,9), (4,5,7), (4,5,8), (4,5,9), (4,6,7),
  (4,6,8), (4,6,9), (5,6,7), (5,6,8), (5,6,9)]

set_option maxRecDepth 18000 in
private theorem triplesTen_ok : ∀ t ∈ triplesTen,
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    cyclicTriple (colourTen t.1) (colourTen t.2.1) (colourTen t.2.2) = true := by
  decide

theorem triplesTen_card : (triplesTen.map vertices).toFinset.card = 75 := by decide

/-- The ten-vertex tetrahedron-free extremal family has at least 75 edges. -/
theorem order_ten_lower : 75 ≤ Hypergraph.cliqueExtremalNumber 10 3 4 := by
  rw [← triplesTen_card]
  exact listed_triples_le colourTen triplesTen triplesTen_ok

end FleetHelpers.CyclicCounts
