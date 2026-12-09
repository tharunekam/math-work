module
prelude
public import BinaryExplicitCofactors

/-! Check the exact declared conclusion and its assumptions. -/
example {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hb : padicValNat 2 n = 2*m) (odd : Odd m) :
    ∀ d ∈ ([67,139,193,373,409,499] : List ℕ), ¬d ∣ m :=
  BinaryCofactor53.explicit_binary_divisors h uniq hb odd

#print axioms BinaryCofactor53.explicit_binary_divisors
