import Init

/-! The change of the registered ratio at a successor prime is exactly
`(p+1)/p`. The products below telescope along every sequence of transitions,
including those obtained with different prices or stopping policies. -/
namespace MathFleet.W406.TraceRatio

def numerators : List Nat → Nat
  | [] => 1
  | p :: ps => (p+1) * numerators ps

def denominators : List Nat → Nat
  | [] => 1
  | p :: ps => p * denominators ps

/-- The common multiplier is the product of the removed factors, including
any threes. The two integer identities avoid division. -/
inductive Trace (n₀ d₀ : Nat) : Nat → Nat → List Nat → Prop
  | root : Trace n₀ d₀ n₀ d₀ []
  | step {n d n' d' p a : Nat} {ps : List Nat}
      (prefix : Trace n₀ d₀ n d ps) (positive : 0 < a) (primePos : 0 < p)
      (numerator : n' * a = n * (p+1)) (denominator : d' * a = d * p) :
      Trace n₀ d₀ n' d' (p :: ps)

theorem Trace.balance {n₀ d₀ n d : Nat} {ps : List Nat} (h : Trace n₀ d₀ n d ps) :
    n * (d₀ * denominators ps) = d * (n₀ * numerators ps) := by
  induction h with
  | root => simp [denominators, numerators, Nat.mul_comm]
  | @step n d n' d' p a ps prefix positive primePos numerator denominator ih =>
    have scaled :
        (n' * (d₀ * denominators (p :: ps))) * a =
        (d' * (n₀ * numerators (p :: ps))) * a := by
      change (n' * (d₀ * (p * denominators ps))) * a =
        (d' * (n₀ * ((p+1) * numerators ps))) * a
      calc
        _ = (n' * a) * ((d₀ * denominators ps) * p) := by ac_rfl
        _ = (n * (p+1)) * ((d₀ * denominators ps) * p) := by rw [numerator]
        _ = (n * (d₀ * denominators ps)) * (p * (p+1)) := by ac_rfl
        _ = (d * (n₀ * numerators ps)) * (p * (p+1)) := by rw [ih]
        _ = (d * p) * ((n₀ * numerators ps) * (p+1)) := by ac_rfl
        _ = (d' * a) * ((n₀ * numerators ps) * (p+1)) := by rw [denominator]
        _ = _ := by ac_rfl
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right scaled.le positive)
      (Nat.le_of_mul_le_mul_right scaled.ge positive)

theorem Trace.denominators_pos {n₀ d₀ n d : Nat} {ps : List Nat}
    (h : Trace n₀ d₀ n d ps) : 0 < denominators ps := by
  induction h with
  | root => decide
  | step prefix positive primePos numerator denominator ih =>
    exact Nat.mul_pos primePos ih

/-- Terminality is decided by the root ratio and the primes already inserted. -/
theorem Trace.terminal_iff {n₀ d₀ n d : Nat} {ps : List Nat}
    (h : Trace n₀ d₀ n d ps) (base : 0 < d₀) (current : 0 < d) :
    d ≤ n ↔ d₀ * denominators ps ≤ n₀ * numerators ps := by
  have balance := h.balance
  constructor
  · intro terminal
    have scaled := Nat.mul_le_mul_right (d₀ * denominators ps) terminal
    rw [balance, Nat.mul_comm d (d₀ * denominators ps),
      Nat.mul_comm d (n₀ * numerators ps)] at scaled
    exact Nat.le_of_mul_le_mul_right scaled current
  · intro crossed
    have scaled := Nat.mul_le_mul_left d crossed
    rw [← balance] at scaled
    exact Nat.le_of_mul_le_mul_right scaled (Nat.mul_pos base h.denominators_pos)

#print axioms Trace.balance
#print axioms Trace.terminal_iff
end MathFleet.W406.TraceRatio
