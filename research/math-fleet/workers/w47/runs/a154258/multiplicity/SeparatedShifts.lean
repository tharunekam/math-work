module

public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

public section
namespace A154258.Multiplicity

/-- A Fibonacci square below its double-index Fibonacci threshold fits wholly
inside the gap to the linear Fibonacci number two indices later. -/
theorem shift_lt_next_linear {s t u : ℕ} (ht : 2*t+1 ≤ s) (hs : s+2 ≤ u) :
    Nat.fib s + Nat.fib t^2 < Nat.fib u := by
  have h1 : Nat.fib t^2 < Nat.fib (2*t+1) := by
    rw [Nat.fib_two_mul_add_one]
    have h := Nat.fib_pos.mpr (Nat.succ_pos t)
    have hp : 0 < Nat.fib (t+1)^2 := Nat.pow_pos h
    omega
  have h2 := Nat.fib_mono ht
  have h3 := @Nat.fib_le_fib_succ s
  have h4 := Nat.fib_mono hs
  have h5 := @Nat.fib_add_two s
  omega

/-- On a separated rectangle, equality of admissible Fibonacci shifts forces
equality of both indices, so distinct triples at the same total use distinct primes. -/
theorem separated_shift_injective {s t u v : ℕ}
    (hst : 2*t+1 ≤ s) (huv : 2*v+1 ≤ u)
    (hsu : s=u ∨ s+2≤u ∨ u+2≤s) (ht : 2≤t) (hv : 2≤v)
    (heq : Nat.fib s + Nat.fib t^2 = Nat.fib u + Nat.fib v^2) :
    s=u ∧ t=v := by
  rcases hsu with rfl | h | h
  · refine ⟨rfl,?_⟩
    have he : Nat.fib t^2 = Nat.fib v^2 := Nat.add_left_cancel heq
    have hf : Nat.fib t = Nat.fib v := by nlinarith
    rcases lt_trichotomy t v with h | h | h
    · have h' := (Nat.fib_lt_fib ht).mpr h
      omega
    · exact h
    · have h' := (Nat.fib_lt_fib hv).mpr h
      omega
  · have h' := shift_lt_next_linear hst h
    omega
  · have h' := shift_lt_next_linear huv h
    omega

end A154258.Multiplicity

#print axioms A154258.Multiplicity.shift_lt_next_linear
#print axioms A154258.Multiplicity.separated_shift_injective
