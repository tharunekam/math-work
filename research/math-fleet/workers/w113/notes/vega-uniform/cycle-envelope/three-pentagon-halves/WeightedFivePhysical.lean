import WeightedFiveExact
import CyclicFibreGeneral

open scoped BigOperators
open W113Vega13
namespace VegaCyclicFibres.Physical
open VegaC00Primitive
open VegaCyclicFibres
noncomputable section

/-- For every real unit weighting supported on any one of the 42 original
maximal five-cycle blow-ups, the five class masses give the precise minimum. -/
theorem original_arbitrary_cycle_minimum {r : Record} (mem : r∈maximal)
    (w : Vertex → ℝ) (nonneg : ∀ v,0≤w v)
    (support : ∀ v,w v≠0 → bit r.1 (FlatVega.flatten v).val=true)
    (mass : (∑ v,w v)=1) :
    IsLeast (VegaFibreLift.feasibleEnergies Adj w (1/2))
      (VegaWeightedFive.optimum (VegaBalancedCollapse.fiber (fiberMap r) w)) := by
  apply original_minimum_from_cycle mem w nonneg support
  apply VegaWeightedFive.exact_cycle_minimum
  · intro i
    unfold VegaBalancedCollapse.fiber
    apply Finset.sum_nonneg
    intro v _
    by_cases h : fiberMap r v=i <;> simp [h,nonneg v]
  · exact (VegaBalancedCollapse.fiber_mass (fiberMap r) w).trans mass

end
end VegaCyclicFibres.Physical
#print axioms VegaCyclicFibres.Physical.original_arbitrary_cycle_minimum
