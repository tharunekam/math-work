import Mathlib

/-!
An exactly aligned endpoint paying the prime 23 beyond the squared-size filter.

The width is 19 and the Mersenne alignment modulus is 2743489034562276000.
At the endpoint below, both the descending-window valuation and the central
binomial valuation at 23 equal 19, while 23^38 exceeds twice the endpoint.

This is a local payment counterexample to an overextended size criterion.
It does not assert full-window divisibility or payment at every larger prime.
The binomial valuation is certified by a finite Kummer filter; the enormous
binomial coefficient is never expanded or factored.
-/

namespace Research.Erdos396.AlignedLocalThreshold

private abbrev endpoint : ℕ :=
  134331613814595916924579668740094717436029261599999

private theorem window_remainder :
    endpoint.descFactorial 19 % (23 : ℕ) ^ 20 = 10 * 23 ^ 19 := by
  norm_num [endpoint, Nat.descFactorial_eq_prod_range, Finset.prod_range_succ]

private theorem window_valuation : (endpoint.descFactorial 19).factorization 23 = 19 := by
  have hp : Nat.Prime 23 := by norm_num
  have hn : endpoint.descFactorial 19 ≠ 0 :=
    (Nat.descFactorial_pos.mpr (by norm_num [endpoint])).ne'
  have hpow : (23 : ℕ) ^ 19 ∣ 23 ^ 20 := pow_dvd_pow 23 (by decide)
  have hzero : endpoint.descFactorial 19 % (23 : ℕ) ^ 19 = 0 := by
    calc
      endpoint.descFactorial 19 % (23 : ℕ) ^ 19 =
          (endpoint.descFactorial 19 % (23 : ℕ) ^ 20) % (23 : ℕ) ^ 19 :=
        (Nat.mod_mod_of_dvd _ hpow).symm
      _ = 0 := by rw [window_remainder]; norm_num
  have hnot : ¬ (23 : ℕ) ^ 20 ∣ endpoint.descFactorial 19 := by
    intro hdiv
    have hz := Nat.mod_eq_zero_of_dvd hdiv
    rw [window_remainder] at hz
    norm_num at hz
  have hlo : 19 ≤ (endpoint.descFactorial 19).factorization 23 :=
    (hp.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero hzero)
  have hhi : (endpoint.descFactorial 19).factorization 23 < 20 := by
    by_contra hge
    exact hnot ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  omega

private theorem binomial_valuation : endpoint.centralBinom.factorization 23 = 19 := by
  have hp : Nat.Prime 23 := by norm_num
  have hb : Nat.log 23 (endpoint + endpoint) < 38 :=
    Nat.log_lt_of_lt_pow (by norm_num [endpoint]) (by norm_num [endpoint])
  have hcarry : (Finset.Ico 1 38).filter
      (fun i : ℕ => 23 ^ i ≤ endpoint % 23 ^ i + endpoint % 23 ^ i) =
      ({1, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37} :
        Finset ℕ) := by
    decide
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb, hcarry]
  decide

/-- Exact Mersenne alignment and exact local payment at 23 coexist with failure
of the uniform squared-prime-power size bound at width 19. -/
theorem exact_aligned_local_counterexample :
    (2743489034562276000 : ℕ) ∣
      134331613814595916924579668740094717436029261599999 + 1 ∧
    ((134331613814595916924579668740094717436029261599999 : ℕ).descFactorial 19).factorization 23 = 19 ∧
    (134331613814595916924579668740094717436029261599999 : ℕ).centralBinom.factorization 23 = 19 ∧
    2 * (134331613814595916924579668740094717436029261599999 : ℕ) < 23 ^ 38 := by
  refine ⟨?_, window_valuation, binomial_valuation, ?_⟩
  · refine ⟨48963787397104921106123547246600, ?_⟩
    norm_num
  · norm_num

end Research.Erdos396.AlignedLocalThreshold


namespace Research.Erdos396.AlignedLocalThreshold.Guards

theorem exact_aligned_local_counterexample :
    (2743489034562276000 : ℕ) ∣
      134331613814595916924579668740094717436029261599999 + 1 ∧
    ((134331613814595916924579668740094717436029261599999 : ℕ).descFactorial 19).factorization 23 = 19 ∧
    (134331613814595916924579668740094717436029261599999 : ℕ).centralBinom.factorization 23 = 19 ∧
    2 * (134331613814595916924579668740094717436029261599999 : ℕ) < 23 ^ 38 :=
  _root_.Research.Erdos396.AlignedLocalThreshold.exact_aligned_local_counterexample

end Research.Erdos396.AlignedLocalThreshold.Guards


#print axioms _root_.Research.Erdos396.AlignedLocalThreshold.exact_aligned_local_counterexample
#print axioms _root_.Research.Erdos396.AlignedLocalThreshold.Guards.exact_aligned_local_counterexample
