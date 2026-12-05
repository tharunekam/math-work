import BoxPolicy
import BalancedFiveCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace VegaWeightedFive
noncomputable section

abbrev Point := Fin 5 → ℝ
def hop (i : Fin 5) (n : ℕ) : Fin 5 := ⟨(i.val+n)%5, Nat.mod_lt _ (by decide)⟩
def capacity (d : Point) (i : Fin 5) : ℝ := d (hop i 1) + d (hop i 2)
def total (d : Point) : ℝ := d 0 + d 1 + d 2 + d 3 + d 4
def energy (x : Point) : ℝ := x 0*x 1 + x 1*x 2 + x 2*x 3 + x 3*x 4 + x 4*x 0
def BelowCandidates (d : Point) (K : ℝ) : Prop :=
  ∀ i, K ≤ d i * capacity d i ∧ K ≤ d i * capacity d (hop i 2)

theorem energy_eq (x : Point) : VegaTransport.form VegaBalancedCollapse.cycleAdj x x / 2 = energy x :=
  VegaBalancedCollapse.cycle_energy x

end
end VegaWeightedFive
