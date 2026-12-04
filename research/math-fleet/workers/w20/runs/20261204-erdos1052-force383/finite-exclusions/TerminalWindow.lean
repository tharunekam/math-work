import Mathlib

/- Assemble after MinimumTerminal, OddTerminalCost, ReservedTerminalBudget
   and TerminalTokenCount. No canonical axiom beyond the balance is used. -/

open scoped BigOperators

namespace FleetTerminalWindow

/-- The part of the remaining support below an exclusive upper endpoint. -/
def window (R : Finset ℕ) (T : ℕ) : Finset ℕ := R.filter (fun r => r < T)

theorem window_mem {R : Finset ℕ} {T r : ℕ} :
    r ∈ window R T ↔ r ∈ R ∧ r < T := Finset.mem_filter

/-- Joint terminality holds throughout the window below 2m−1 when m is
    any common lower bound for the remaining support primes. -/
theorem all_terminal (R : Finset ℕ) (m T : ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 3 < r) (lower : ∀ r ∈ R, m ≤ r)
    (width : T < 2 * m) :
    ∀ r ∈ window R T, ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro r hr q hq edge
  obtain ⟨hrR, hrT⟩ := window_mem.mp hr
  have growth := FleetMinimumTerminal.prime_successor_growth
    (primes q hq).1 (primes r hrR).1 (primes q hq).2 (primes r hrR).2 edge
  have bound := lower q hq
  omega

/-- All chosen odd successor costs divide the same scalar budget jointly.
    An independently certified wider endpoint may supply the terminal proof. -/
theorem joint_odd_budget_of_terminal (R : Finset ℕ) (p v D T z : ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 3 < r) (hz : z ∈ R) (z_large : T ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (terminal : ∀ r ∈ window R T, ∀ q ∈ R, ¬ q ∣ r + 1)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r)) :
    (∏ r ∈ window R T, FleetOddTerminalCost.oddCost r) ∣ D := by
  have sub : window R T ⊆ R := fun _ h => (window_mem.mp h).1
  have outside : z ∉ window R T := fun h => (not_lt.mpr z_large) (window_mem.mp h).2
  have spent := FleetReservedTerminalBudget.reserved_terminal_budget
    R (window R T) sub p v (9 * D) z hz outside seed reserve primes terminal balance
  exact FleetOddTerminalCost.odd_cost_product_dvd (window R T) (p - v) D
    (FleetTerminalTokenCount.cancel_reserved_nine (window R T) (p - v) D spent)

theorem joint_odd_budget (R : Finset ℕ) (p v D m T z : ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ 3 < r) (lower : ∀ r ∈ R, m ≤ r)
    (width : T < 2 * m) (hz : z ∈ R) (z_large : T ≤ z)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r)) :
    (∏ r ∈ window R T, FleetOddTerminalCost.oddCost r) ∣ D :=
  joint_odd_budget_of_terminal R p v D T z primes hz z_large seed reserve
    (all_terminal R m T primes lower width) balance

/-- A product over an arbitrary remaining subset is covered numerically by
    multiplying only the profitable exchange factors over the whole suffix. -/
theorem exchange_product_upper (E S : Finset ℕ) (gain : ℕ → ℚ)
    (sub : S ⊆ E) (nonneg : ∀ q ∈ S, 0 ≤ gain q) :
    (∏ q ∈ S, gain q) ≤ ∏ q ∈ E, max 1 (gain q) := by
  classical
  have profit : (∏ q ∈ S, gain q) ≤ ∏ q ∈ S, max 1 (gain q) :=
    Finset.prod_le_prod nonneg (fun q _ => le_max_right _ _)
  have floor : ∀ F : Finset ℕ, (1 : ℚ) ≤ ∏ q ∈ F, max 1 (gain q) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      rw [Finset.prod_insert ha]
      calc
        (1 : ℚ) = 1 * 1 := by norm_num
        _ ≤ max 1 (gain a) * (∏ q ∈ F, max 1 (gain q)) :=
          mul_le_mul (le_max_left _ _) ih zero_le_one (zero_le_one.trans (le_max_left _ _))
  calc
    (∏ q ∈ S, gain q) ≤ ∏ q ∈ S, max 1 (gain q) := profit
    _ = 1 * (∏ q ∈ S, max 1 (gain q)) := by rw [one_mul]
    _ ≤ (∏ q ∈ E \ S, max 1 (gain q)) * (∏ q ∈ S, max 1 (gain q)) :=
      mul_le_mul_of_nonneg_right (floor (E \ S)) (zero_le_one.trans (floor S))
    _ = ∏ q ∈ E, max 1 (gain q) := Finset.prod_sdiff sub

end FleetTerminalWindow
