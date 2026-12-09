import Positive

namespace A154258.MaximumCommonPrime

/-- A Fibonacci rank of apparition exists for every positive modulus. -/
theorem fibonacci_rank (q : ℕ) (hq : q ≠ 0) :
    ∃ r > 0, ∀ n : ℕ, q ∣ Nat.fib n ↔ r ∣ n := by
  classical
  obtain ⟨d,hd,period⟩ := A154258.fib_period_multiple q hq
  have exists_zero : ∃ k : ℕ, 0 < k ∧ q ∣ Nat.fib k := by
    refine ⟨d,hd,Nat.modEq_zero_iff_dvd.mp ?_⟩
    simpa using period 0 1
  let r := Nat.find exists_zero
  have spec : 0 < r ∧ q ∣ Nat.fib r := Nat.find_spec exists_zero
  refine ⟨r,spec.1,?_⟩
  intro n
  constructor
  · intro hn
    have common : q ∣ Nat.fib (n.gcd r) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hn spec.2
    have smallest : r ≤ n.gcd r := Nat.find_min' exists_zero
      ⟨Nat.gcd_pos_of_pos_right n spec.1,common⟩
    exact Nat.gcd_eq_right_iff_dvd.mp (Nat.le_antisymm (Nat.gcd_le_right n spec.1) smallest)
  · intro hr
    exact dvd_trans spec.2 (Nat.fib_dvd r n hr)

#print axioms fibonacci_rank
end A154258.MaximumCommonPrime
