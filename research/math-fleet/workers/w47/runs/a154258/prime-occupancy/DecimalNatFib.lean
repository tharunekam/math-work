module

public import DecimalIndexCRT
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq

public section
namespace A154258.Decimal

theorem fibPair_eq_nat_fib (n : ℕ) : fibPair n=(Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => simp [fibPair]
  | succ n ih =>
    rw [fibPair,ih]
    change (Nat.fib (n+1),Nat.fib n+Nat.fib (n+1)) =
      (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

/-- Arbitrary binary and quinary residues are selected independently,
provided that the binary target is odd. -/
theorem fibonacci_independent_residues (a b v w : ℕ) (hv : v%2=1) :
    ∃ n : ℕ, Nat.ModEq (2^a) (Nat.fib n) v ∧ Nat.ModEq (5^b) (Nat.fib n) w := by
  obtain ⟨n,hv',hw'⟩ := binary_quinary_residues a b v w hv
  rw [fibPair_eq_nat_fib] at hv' hw'
  have h2 : Nat.ModEq (4*2^a) (Nat.fib n) v := hv'
  have h5 : Nat.ModEq (5*5^b) (Nat.fib n) w := hw'
  exact ⟨n,h2.of_dvd (dvd_mul_left _ _),h5.of_dvd (dvd_mul_left _ _)⟩

theorem fibonacci_odd_binary_quinary_class (a b z : ℕ) (hz : z%2=1) :
    ∃ n : ℕ, Nat.ModEq (2^a*5^b) (Nat.fib n) z := by
  obtain ⟨n,h2,h5⟩ := fibonacci_independent_residues a b z z hz
  have cp : Nat.Coprime (2^a) (5^b) := ((show Nat.Coprime 2 5 by decide).pow_left a).pow_right b
  exact ⟨n,(Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h2,h5⟩⟩

/-- Every odd terminal decimal string occurs in the Fibonacci sequence. -/
theorem fibonacci_every_odd_decimal_suffix (digits z : ℕ) (hz : z%2=1) :
    ∃ n : ℕ, Nat.ModEq (10^digits) (Nat.fib n) z := by
  simpa only [←Nat.mul_pow] using fibonacci_odd_binary_quinary_class digits digits z hz

end A154258.Decimal

#print axioms A154258.Decimal.fibonacci_independent_residues
#print axioms A154258.Decimal.fibonacci_odd_binary_quinary_class
#print axioms A154258.Decimal.fibonacci_every_odd_decimal_suffix
