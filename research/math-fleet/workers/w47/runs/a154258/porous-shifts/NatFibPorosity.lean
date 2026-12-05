module

public import CoreFibonacciPorosity
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Porosity

/-- The local porosity bound for the exact Fibonacci function of the upstream
problem. Every prime summand on the indicated interval exceeds its length. -/
theorem nat_fib_large_prime_interval (Y H : ℕ) (base : 4096 ≤ H) (locality : H ≤ Y) :
    ∃ a, Y ≤ a ∧ a+H/4096 ≤ Y+H ∧ ∀ n, a ≤ n → n ≤ a+H/4096 →
      ∀ p i j, p+Nat.fib i+Nat.fib j^2=n → H/4096 < p :=
  let h := recurrence_doubles Nat.fib Nat.fib_zero (fun _ => Nat.fib_add_two)
  large_complement_interval h (square_doubles h) Y H base locality

end A154258.Porosity

#print axioms A154258.Porosity.nat_fib_large_prime_interval
