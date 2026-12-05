import FleetHelpers.CyclicBlocks
import FleetHelpers.RoundedDeletion

namespace FleetHelpers.NextOrders

/-- The cyclic construction on three blocks supplies 102 and 136 edges. -/
theorem cyclic_lower :
    102 ≤ Hypergraph.cliqueExtremalNumber 11 3 4 ∧
    136 ≤ Hypergraph.cliqueExtremalNumber 12 3 4 :=
  ⟨CyclicBlocks.finite_bound 3 4 4, CyclicBlocks.finite_bound 4 4 4⟩

/-- A 102-edge optimum at order 11 forces the exact 12-vertex optimum. -/
theorem twelve_of_eleven
    (hu : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102) :
    Hypergraph.cliqueExtremalNumber 12 3 4 = 136 :=
  le_antisymm (RoundedDeletion.bound_spec (by decide : 3 ≤ 11) hu 1) cyclic_lower.2

/-- Only these three consecutive pairs of optima survive integer vertex deletion. -/
theorem possibilities_of_ten
    (hu : Hypergraph.cliqueExtremalNumber 10 3 4 ≤ 75) :
    (Hypergraph.cliqueExtremalNumber 11 3 4 = 102 ∧
      Hypergraph.cliqueExtremalNumber 12 3 4 = 136) ∨
    (Hypergraph.cliqueExtremalNumber 11 3 4 = 103 ∧
      Hypergraph.cliqueExtremalNumber 12 3 4 = 136) ∨
    (Hypergraph.cliqueExtremalNumber 11 3 4 = 103 ∧
      Hypergraph.cliqueExtremalNumber 12 3 4 = 137) := by
  have h₁ : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 103 :=
    RoundedDeletion.bound_spec (by decide : 3 ≤ 10) hu 1
  have h₂ : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 137 :=
    RoundedDeletion.bound_spec (by decide : 3 ≤ 10) hu 2
  obtain ⟨l₁,l₂⟩ := cyclic_lower
  by_cases h : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102
  · exact Or.inl ⟨by omega, twelve_of_eleven h⟩
  · omega

end FleetHelpers.NextOrders
