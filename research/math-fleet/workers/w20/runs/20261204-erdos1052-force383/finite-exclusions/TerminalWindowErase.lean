import Mathlib

/- Requires OddTerminalCost. The window witness wrapper is kept separate
   from this purely arithmetic simultaneous erasure lemma. -/

open scoped BigOperators

namespace FleetTerminalWindow

def dyadicSpend (E : Finset ℕ) : ℕ := ∑ r ∈ E, (r + 1).factorization 2

def oddSpend (E : Finset ℕ) : ℕ := ∏ r ∈ E, FleetOddTerminalCost.oddCost r

theorem successor_product (E : Finset ℕ) :
    (∏ r ∈ E, (r + 1)) = 2 ^ dyadicSpend E * oddSpend E := by
  classical
  unfold dyadicSpend oddSpend
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
    have atom : a + 1 = 2 ^ (a + 1).factorization 2 * FleetOddTerminalCost.oddCost a :=
      (Nat.ordProj_mul_ordCompl_eq_self (a + 1) 2).symm
    calc
      (a + 1) * ((2 ^ ∑ r ∈ E, (r + 1).factorization 2) *
          ∏ r ∈ E, FleetOddTerminalCost.oddCost r) =
        (2 ^ (a + 1).factorization 2 * FleetOddTerminalCost.oddCost a) *
          ((2 ^ ∑ r ∈ E, (r + 1).factorization 2) * ∏ r ∈ E, FleetOddTerminalCost.oddCost r) :=
            congrArg (fun x : ℕ => x * _) atom
      _ = _ := by ring

/-- Multiple support primes can be removed in one equality. The certificate
    specifies only the product identity for the updated budget. -/
theorem erase_window_balance (R E : Finset ℕ) (sub : E ⊆ R) (p v D nextD : ℕ)
    (enough : v + dyadicSpend E ≤ p)
    (accounted : D * (∏ r ∈ E, r) = oddSpend E * nextD)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ R \ E, (r + 1)) =
      2 ^ (p - (v + dyadicSpend E)) * (9 * nextD) * (∏ r ∈ R \ E, r) := by
  classical
  have all_succ : (∏ r ∈ R \ E, (r + 1)) * (∏ r ∈ E, (r + 1)) =
      ∏ r ∈ R, (r + 1) := Finset.prod_sdiff sub
  have all_primes : (∏ r ∈ R \ E, r) * (∏ r ∈ E, r) = ∏ r ∈ R, r :=
    Finset.prod_sdiff sub
  have positive : 0 < 2 ^ dyadicSpend E * oddSpend E := by
    apply Nat.mul_pos (pow_pos (by decide) _)
    exact Finset.prod_pos (fun r _ => FleetOddTerminalCost.oddCost_pos r)
  have splitPower : 2 ^ (p - v) = 2 ^ dyadicSpend E * 2 ^ (p - (v + dyadicSpend E)) := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left positive
  calc
    (2 ^ dyadicSpend E * oddSpend E) * ((2 ^ p + 1) * (∏ r ∈ R \ E, (r + 1))) =
      (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) := by
        rw [← all_succ, successor_product E]
        ring
    _ = 2 ^ (p - v) * (9 * D) * (∏ r ∈ R, r) := balance
    _ = 2 ^ dyadicSpend E * 2 ^ (p - (v + dyadicSpend E)) * 9 *
          (D * (∏ r ∈ E, r)) * (∏ r ∈ R \ E, r) := by
        rw [splitPower, ← all_primes]
        ring
    _ = (2 ^ dyadicSpend E * oddSpend E) *
          (2 ^ (p - (v + dyadicSpend E)) * (9 * nextD) * (∏ r ∈ R \ E, r)) := by
        rw [accounted]
        ring

end FleetTerminalWindow
