import CyclicFibreKernel
import BalancedFiveCollapse
import H1Bridge
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open W113Vega13
namespace VegaCyclicFibres.Physical
open VegaC00Primitive
open VegaCyclicFibres
noncomputable section

def fiberMap (r : Record) (v : Vertex) : Fin 5 :=
  ⟨label r (FlatVega.flatten v).val, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 32000 in
private theorem registered_graph : ∀ i j : Fin 13,
    edge i.val j.val=true ↔ FlatVega.graph i j := by decide +kernel

/-- Every balanced weighting on any of the 42 explicitly listed maximal
five-cycle blow-ups has exactly the extremal unordered sparse-half cost. -/
theorem original_balanced_minimum {r : Record} (mem : r∈maximal)
    (w : Vertex → ℝ) (nonneg : ∀ v, 0 ≤ w v)
    (support : ∀ v, w v ≠ 0 → bit r.1 (FlatVega.flatten v).val = true)
    (balanced : ∀ k, VegaBalancedCollapse.fiber (fiberMap r) w k = 1/5) :
    IsLeast {z : ℝ | ∃ x : Vertex → ℝ, (∀ v,0≤x v ∧ x v≤w v) ∧
      (∑ v,x v)=1/2 ∧ VegaTransport.form Adj x x/2=z} (1/50) := by
  apply VegaBalancedCollapse.minimum_unordered (fiberMap r) Adj w nonneg balanced
  intro v q hv hq
  rw [FlatVega.graph_agrees v q, ← registered_graph, edge_agreement mem _ _ (support v hv) (support q hq)]
  simp only [cycleTest, decide_eq_true_eq, VegaBalancedCollapse.cycleAdj, fiberMap]

end
end VegaCyclicFibres.Physical
#print axioms VegaCyclicFibres.Physical.original_balanced_minimum
