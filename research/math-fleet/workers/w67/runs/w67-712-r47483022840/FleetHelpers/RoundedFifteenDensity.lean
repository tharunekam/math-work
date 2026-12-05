import FleetHelpers.RoundedFifteen
import FleetHelpers.MissingDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FleetHelpers.RoundedFifteen

open FleetHelpers.Erdos712

private theorem choose_product (q : ℕ) :
    6 * (10*q+15).choose 3 = (10*q+15)*(10*q+14)*(10*q+13) := by
  change (Nat.factorial 3) * (10*q+15).choose 3 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
  change (10*q+13)*((10*q+14)*((10*q+15)*1)) = _
  ring

private theorem budget (q : ℕ) :
    5 * poly q 420 589 275 = 3 * (10*q+15).choose 3 + 10*(q+1) := by
  unfold poly
  nlinarith only [choose_product q]

private theorem choose_large (q : ℕ) : (q+1)^2 ≤ (10*q+15).choose 3 := by
  nlinarith only [choose_product q, Nat.zero_le q, Nat.zero_le (q^2), Nat.zero_le (q^3)]

/-- Integral deletion from the fifteen-vertex bound gives a density at most
three fifths. Each term in the progression is compared with the registered
limit before applying the cubic estimate. -/
theorem density_le_three_fifths {d : ℝ} (small : Hypergraph.cliqueExtremalNumber 15 3 4 ≤ 275)
    (hd : HasDensity 4 3 d) : d ≤ 3/5 := by
  by_contra! large
  have delta : 0 < 5*d-3 := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (10/(5*d-3))
  have chosen : (10 : ℝ) < (q : ℝ)*(5*d-3) := (div_lt_iff₀ delta).mp hq
  let C := (10*q+15).choose 3
  let P := poly q 420 589 275
  have pos : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 3 ≤ 10*q+15 by omega))
  have bound := density_le_finite (show 3 ≤ 10*q+15 by omega) hd
  change d ≤ (Hypergraph.cliqueExtremalNumber (10*q+15) 3 4 : ℝ) / (C : ℝ) at bound
  have upper : d*(C : ℝ) ≤ (P : ℝ) :=
    ((le_div_iff₀ pos).mp bound).trans (by exact_mod_cast extremal_envelope small q)
  have exactBudget : 5*(P : ℝ) = 3*(C : ℝ)+10*((q : ℝ)+1) := by
    exact_mod_cast budget q
  have quadratic : ((q : ℝ)+1)^2 ≤ (C : ℝ) := by exact_mod_cast choose_large q
  have upperGap : (5*d-3)*(C : ℝ) ≤ 10*((q : ℝ)+1) := by
    nlinarith only [upper,exactBudget]
  have qpos : 0 < (q : ℝ)+1 := by positivity
  have strict : 10*((q : ℝ)+1) < (5*d-3)*(((q : ℝ)+1)^2) := by
    nlinarith only [mul_lt_mul_of_pos_right chosen qpos,mul_pos delta qpos]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left quadratic delta.le).trans upperGap)) strict

#print axioms density_le_three_fifths
end FleetHelpers.RoundedFifteen
