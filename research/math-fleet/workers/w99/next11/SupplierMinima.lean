import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

/-! Kernel certificates for the seven supplier minima in the W99 supplier-ledger audit.
The shared-supplier constraints come from the five-prime cancellation branch at 1d6afb64.
These conditional bounds can be reused by the registered next-prime-11 proof. -/

namespace MathFleet.W99.SupplierMinima

private theorem ne_composite {r a b : Nat} (prime : r.Prime) (ha : a ≠ 1) (hb : b ≠ 1) :
    r ≠ a * b := fun h => Nat.not_prime_mul ha hb (h ▸ prime)

theorem eleven {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 11 ∣ r + 1) : 43 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  have h2 : r ≠ 21 := ne_composite (a := 3) (b := 7) prime (by decide) (by decide)
  by_contra too_small
  have bound : j < 2 := by omega
  have small : j = 0 ∨ j = 1 := by omega
  rcases small with h | h <;> omega

theorem thirteen {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 13 ∣ r + 1) : 103 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  have h2 : r ≠ 25 := ne_composite (a := 5) (b := 5) prime (by decide) (by decide)
  have h4 : r ≠ 51 := ne_composite (a := 3) (b := 17) prime (by decide) (by decide)
  have h6 : r ≠ 77 := ne_composite (a := 7) (b := 11) prime (by decide) (by decide)
  by_contra too_small
  have bound : j < 4 := by omega
  have small : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases small with h | h | h | h <;> omega

theorem nineteen {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 19 ∣ r + 1) : 37 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  by_contra too_small
  have bound : j < 1 := by omega
  have small : j = 0 := by omega
  omega

theorem eleven_thirteen {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 143 ∣ r + 1) : 571 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  have h2 : r ≠ 285 := ne_composite (a := 3) (b := 95) prime (by decide) (by decide)
  by_contra too_small
  have bound : j < 2 := by omega
  have small : j = 0 ∨ j = 1 := by omega
  rcases small with h | h <;> omega

theorem eleven_nineteen {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 209 ∣ r + 1) (spent : ¬ 5 ∣ r + 1) : 3343 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  have h2 : r ≠ 417 := ne_composite (a := 3) (b := 139) prime (by decide) (by decide)
  have h4 : r ≠ 835 := ne_composite (a := 5) (b := 167) prime (by decide) (by decide)
  have h6 : r ≠ 1253 := ne_composite (a := 7) (b := 179) prime (by decide) (by decide)
  have h8 : r ≠ 1671 := ne_composite (a := 3) (b := 557) prime (by decide) (by decide)
  have h12 : r ≠ 2507 := ne_composite (a := 23) (b := 109) prime (by decide) (by decide)
  have h14 : r ≠ 2925 := ne_composite (a := 3) (b := 975) prime (by decide) (by decide)
  by_contra too_small
  have bound : j < 8 := by omega
  have small : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases small with h | h | h | h | h | h | h | h <;> omega

theorem thirteen_nineteen {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 247 ∣ r + 1) : 1481 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  have h2 : r ≠ 493 := ne_composite (a := 17) (b := 29) prime (by decide) (by decide)
  have h4 : r ≠ 987 := ne_composite (a := 3) (b := 329) prime (by decide) (by decide)
  by_contra too_small
  have bound : j < 3 := by omega
  have small : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases small with h | h | h <;> omega

theorem all_three {r : Nat} (prime : r.Prime) (large : 2 < r)
    (supply : 2717 ∣ r + 1) : 10867 ≤ r := by
  obtain ⟨k, eq⟩ := supply
  have even_succ : 2 ∣ r + 1 := by
    have parity := prime.eq_two_or_odd
    omega
  rw [eq] at even_succ
  have even_k : 2 ∣ k := (Nat.prime_two.dvd_mul.mp even_succ).resolve_left (by decide)
  obtain ⟨j, hj⟩ := even_k
  have h2 : r ≠ 5433 := ne_composite (a := 3) (b := 1811) prime (by decide) (by decide)
  by_contra too_small
  have bound : j < 2 := by omega
  have small : j = 0 ∨ j = 1 := by omega
  rcases small with h | h <;> omega

#print axioms eleven
#print axioms thirteen
#print axioms nineteen
#print axioms eleven_thirteen
#print axioms eleven_nineteen
#print axioms thirteen_nineteen
#print axioms all_three

end MathFleet.W99.SupplierMinima
