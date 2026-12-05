import Init.Data.Int.Lemmas

namespace W122.TwoMarkPolynomial

theorem consecutiveProdNotSquare (n k : Nat) (hn : 0 < n) :
    k*k ≠ n*(n+1) := by
  intro eq
  by_cases h : k ≤ n
  · have le := Nat.mul_self_le_mul_self h
    have lt : n*n < n*(n+1) := Nat.mul_lt_mul_of_pos_left (show n<n+1 by omega) hn
    omega
  · have le := Nat.mul_self_le_mul_self (show n+1 ≤ k by omega)
    have lt : n*(n+1) < (n+1)*(n+1) := Nat.mul_lt_mul_of_pos_right (show n<n+1 by omega) (show 0<n+1 by omega)
    omega

/-- The two coefficients arising from the unramified cubic value at a negative twist root. -/
theorem negativeTwistValue (a r k : Nat) (ha : 0<a) (hr : 0<r) :
    k*k ≠ (a*r)*(a*r+1) := consecutiveProdNotSquare _ _ (Nat.mul_pos ha hr)

/-- Positive-coefficient binomial tail used at c = -t. The coefficients may be arbitrary naturals. -/
def tail (a t m : Nat) (weight : Nat → Nat) : Nat :=
  (a+t)^m + ((List.range m).map fun j => weight j*t^(m-j)*(a+t)^j).sum

theorem tailLower (a t m : Nat) (weight : Nat → Nat) :
    a^m ≤ tail a t m weight := by
  have h := Nat.pow_le_pow_left (Nat.le_add_right a t) m
  unfold tail
  omega

theorem negativeEvaluation (a b t m : Nat) (ha : 0<a) (ht : 0<t) (weight : Nat → Nat) :
    b*(a^m*a^m) < (b+t)*(tail a t m weight * tail a t m weight) := by
  have hp : 0<a^m*a^m := Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos ha)
  have h1 := Nat.mul_lt_mul_of_pos_right (show b < b+t by omega) hp
  have h2 := Nat.mul_le_mul (Nat.le_refl (b+t)) (Nat.mul_self_le_mul_self (tailLower a t m weight))
  omega

#print axioms consecutiveProdNotSquare
#print axioms negativeEvaluation
end W122.TwoMarkPolynomial
