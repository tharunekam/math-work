theorem MathFleetW03Guard.weighted_divisor_pairing (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : _root_.Nat.Prime p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ _root_.Nat.divisors M, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ _root_.Nat.divisors M, ¬ p ∣ u → A (p * u) = A u) :
    (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) * A d) =
      ((p : ℤ) + 1) *
        ∑ u ∈ (_root_.Nat.divisors M).filter (fun u => ¬ p ∣ u),
          ((M / (p * u) : ℕ) : ℤ) * A u :=
  _root_.A086811Review.weighted_divisor_pairing M p A hM hp hpM hzero hpair

theorem MathFleetW03Guard.weighted_divisor_sum_even (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : _root_.Nat.Prime p) (hpodd : _root_.Odd p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ _root_.Nat.divisors M, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ _root_.Nat.divisors M, ¬ p ∣ u → A (p * u) = A u) :
    _root_.Even (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) * A d) :=
  _root_.A086811Review.weighted_divisor_sum_even M p A hM hp hpodd hpM hzero hpair
