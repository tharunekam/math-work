module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import SchurOccupancyLayers

@[expose] public section
namespace Erdos41.OriginalSchurOccupancyLayers
open scoped BigOperators

theorem all_levels (A : Set Nat) (B : NtupleCondition A 3)
    (T M : Nat) (K : Finset Nat) (sep : ∀r∈K,∀s∈K,r<s → 2*r≤s) :
    (∑ k ∈ Finset.range M,∑ r ∈ K,
      (3*(SchurScaleBudget.excess A T r (k+1))^2-SchurScaleBudget.excess A T r (k+1))*
        FiniteOccupancyLayers.increment k)≤4*(3*T-2) :=
  SchurOccupancyLayers.all_levels A B T M K sep

end Erdos41.OriginalSchurOccupancyLayers
#print axioms Erdos41.OriginalSchurOccupancyLayers.all_levels
