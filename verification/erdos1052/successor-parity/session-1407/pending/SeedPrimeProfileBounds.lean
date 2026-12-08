import SeedPrimeProfile
import SeedResidualPure

/-! The marked-prime and parity refinements for the actual list of prime factors. -/
set_option exponentiation.threshold 1000000

namespace SeedPrimeProfileBounds

open SeedPrimeFactorRows (half rows)
open SeedPrimeProfile (valuationSum)

private theorem valuation_sum (m : Nat) : ((rows m).map Prod.snd).sum = valuationSum m := by
  simp [valuationSum, SeedPrimeFactorRows.rows, List.map_map, Function.comp_def]

/-- A lower bound on primes with successor indivisible by 53 suffices for the pure seed. -/
theorem pure_large
    (high : ∀ q, q.Prime → q ∣ half 262144 → ¬53 ∣ q+1 → 786432000000002 ≤ q) :
    valuationSum 262144 + 42 ≤ 262144 := by
  obtain ⟨seed,form⟩ := SeedPrimeProfile.row_data (m := 262144) (Or.inl rfl)
  rw [← valuation_sum]
  apply SeedResidualPure.component (m := 262144) (rows := rows 262144) rfl seed form
    (SeedPrimeFactorRows.factorization _)
  intro q hq
  obtain ⟨prime,divides,valuation⟩ := SeedPrimeFactorRows.member hq
  apply high q prime divides
  intro dvd
  have pos := (by decide : Nat.Prime 53).factorization_pos_of_dvd (Nat.succ_ne_zero q) dvd
  change 0 = (q+1).factorization 53 at valuation
  exact (Nat.ne_of_gt pos) valuation.symm

/-- Even successor valuations for the prime divisors improve both ordinary lower bounds. -/
theorem even {m : Nat} (degree : m=262144 ∨ m=786432)
    (parity : ∀ q, q.Prime → q ∣ half m → (q+1).factorization 53 % 2 = 0) :
    (m=262144 → valuationSum m + 42 ≤ m) ∧
    (m=786432 → valuationSum m + 44 ≤ m) := by
  have positive : 0 < m := by rcases degree with eqn | eqn <;> omega
  obtain ⟨seed,form⟩ := SeedPrimeProfile.row_data degree
  have rows_even (v : Nat × Nat) (hv : v ∈ rows m) : v.2 % 2 = 0 := by
    obtain ⟨hq,divides,valuation⟩ := SeedPrimeFactorRows.member hv
    rw [valuation]
    exact parity v.1 hq divides
  rw [← valuation_sum]
  exact SeedResidualComponent.even (m := m) (rows := rows m) positive seed form
    (SeedPrimeFactorRows.factorization _) rows_even

end SeedPrimeProfileBounds
