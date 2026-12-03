theorem MathFleetW03Guard.mobiusQuotient_mul_prime {p u e : ℕ} (hp : _root_.Nat.Prime p) (he : 0 < e)
    (hpe : ¬ p ∣ e) (hpu : ¬ p ∣ u) :
    (if e ∣ p * u then _root_.ArithmeticFunction.moebius (p * u / e) else (0 : ℤ)) =
      -(if e ∣ u then _root_.ArithmeticFunction.moebius (u / e) else (0 : ℤ)) :=
  _root_.A086811Review.mobiusQuotient_mul_prime hp he hpe hpu

theorem MathFleetW03Guard.mobiusQuotient_eq_zero_of_sq_dvd {p d e : ℕ} (hp : _root_.Nat.Prime p) (he : 0 < e)
    (hpe : ¬ p ∣ e) (hpd : p ^ 2 ∣ d) :
    (if e ∣ d then _root_.ArithmeticFunction.moebius (d / e) else (0 : ℤ)) = 0 :=
  _root_.A086811Review.mobiusQuotient_eq_zero_of_sq_dvd hp he hpe hpd

theorem MathFleetW03Guard.partition_contribution_weighted_sum_even (M n : ℕ) (J : _root_.Finset ℕ) (m : ℕ → ℕ)
    (hM : 0 < M)
    (hparts : ∀ e ∈ J, 0 < e)
    (hmult : ∀ e ∈ J, 0 < m e)
    (hsum : (∑ e ∈ J, e * m e) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, _root_.Nat.Prime p → _root_.Odd p → p ≤ n → p ∣ M) :
    _root_.Even (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun e => if e ∣ d then _root_.ArithmeticFunction.moebius (d / e) else (0 : ℤ)) m) :=
  _root_.A086811Review.partition_contribution_weighted_sum_even
    M n J m hM hparts hmult hsum hn hprimes
