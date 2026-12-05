import GeneralFibreLift
import CyclicFibrePhysical
import Batteries.Tactic.OpenPrivate

open W113Vega13
namespace VegaCyclicFibres.Physical
open VegaC00Primitive
open VegaCyclicFibres
noncomputable section

open private registered_graph from CyclicFibrePhysical

/-- All energies, at arbitrary selected mass m, coincide for every nonnegative
original weighting on one of the 42 verified maximal five-cycle blow-ups. -/
theorem original_feasible_energy_set {r : Record} (mem : r∈maximal)
    (w : Vertex → ℝ) (nonneg : ∀ v,0≤w v)
    (support : ∀ v,w v≠0 → bit r.1 (FlatVega.flatten v).val=true) (m : ℝ) :
    VegaFibreLift.feasibleEnergies Adj w m =
      VegaFibreLift.feasibleEnergies VegaBalancedCollapse.cycleAdj
        (VegaBalancedCollapse.fiber (fiberMap r) w) m := by
  apply VegaFibreLift.feasible_energy_sets (fiberMap r) Adj VegaBalancedCollapse.cycleAdj w m nonneg
  intro v q hv hq
  rw [FlatVega.graph_agrees v q,← registered_graph,
    edge_agreement mem _ _ (support v hv) (support q hq)]
  simp only [cycleTest,decide_eq_true_eq,VegaBalancedCollapse.cycleAdj,fiberMap]

/-- Any exact quotient minimum transfers, including its attainment, to the
original thirteen-vertex graph. All five class masses are allowed to vary. -/
theorem original_minimum_from_cycle {r : Record} (mem : r∈maximal)
    (w : Vertex → ℝ) (nonneg : ∀ v,0≤w v)
    (support : ∀ v,w v≠0 → bit r.1 (FlatVega.flatten v).val=true) (m optimum : ℝ)
    (minimum : IsLeast (VegaFibreLift.feasibleEnergies VegaBalancedCollapse.cycleAdj
      (VegaBalancedCollapse.fiber (fiberMap r) w) m) optimum) :
    IsLeast (VegaFibreLift.feasibleEnergies Adj w m) optimum := by
  rw [original_feasible_energy_set mem w nonneg support m]
  exact minimum

end
end VegaCyclicFibres.Physical
#print axioms VegaCyclicFibres.Physical.original_feasible_energy_set
#print axioms VegaCyclicFibres.Physical.original_minimum_from_cycle
