import Mathlib

/- Requires the general multiplicative prime-token valuation from
   SeparableTokenBound. All positive exchanges are exact rational numbers. -/

open scoped BigOperators

namespace FleetTerminalWindow

/-- A batch replaces the odd cost at each selected prime by that prime.
    Taking any multiplicative prime-token price gives the exact new revenue
    as the old revenue times the known per-item exchange factors. -/
theorem exchange_identity (E : Finset ℕ) (D nextD : ℕ) (cost : ℕ → ℕ)
    (weight charge : ℕ → ℚ) (at_least_one : ∀ q, 1 ≤ weight q)
    (dpos : 0 < D) (npos : 0 < nextD) (epos : ∀ r ∈ E, 0 < r)
    (cpos : ∀ r ∈ E, 0 < cost r)
    (accounted : D * (∏ r ∈ E, r) = (∏ r ∈ E, cost r) * nextD) :
    FleetSeparableTokenBound.primeWeight weight nextD * (∏ r ∈ E, charge r) =
      FleetSeparableTokenBound.primeWeight weight D *
        ∏ r ∈ E, (charge r * FleetSeparableTokenBound.primeWeight weight r /
          FleetSeparableTokenBound.primeWeight weight (cost r)) := by
  classical
  let W := FleetSeparableTokenBound.primeWeight weight
  have posr : 0 < ∏ r ∈ E, r := Finset.prod_pos epos
  have posc : 0 < ∏ r ∈ E, cost r := Finset.prod_pos cpos
  have priced := congrArg W accounted
  change FleetSeparableTokenBound.primeWeight weight (D * (∏ r ∈ E, r)) =
    FleetSeparableTokenBound.primeWeight weight ((∏ r ∈ E, cost r) * nextD) at priced
  rw [FleetSeparableTokenBound.primeWeight_mul weight dpos.ne' posr.ne',
      FleetSeparableTokenBound.primeWeight_mul weight posc.ne' npos.ne',
      FleetSeparableTokenBound.primeWeight_prod weight E (fun r => r) epos,
      FleetSeparableTokenBound.primeWeight_prod weight E cost cpos] at priced
  have nonzero : (∏ r ∈ E, W (cost r)) ≠ 0 :=
    (Finset.prod_pos (fun r _ => lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1)
      (FleetSeparableTokenBound.primeWeight_one_le weight at_least_one (cost r)))).ne'
  change W nextD * (∏ r ∈ E, charge r) =
    W D * ∏ r ∈ E, (charge r * W r / W (cost r))
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← mul_div_assoc]
  apply (eq_div_iff nonzero).2
  calc
    W nextD * (∏ r ∈ E, charge r) * (∏ r ∈ E, W (cost r)) =
      (∏ r ∈ E, charge r) * ((∏ r ∈ E, W (cost r)) * W nextD) := by ring
    _ = (∏ r ∈ E, charge r) * (W D * ∏ r ∈ E, W r) := by rw [← priced]
    _ = _ := by ring

end FleetTerminalWindow
