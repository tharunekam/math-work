import ResidualOddCore
import ResidualInverseLog6070

/-! Lower bounds on the number of residual factors in the stripped balance
and in the original balance with a fixed odd core. The proofs use the
bounded-support estimates of session sess-20261208-2233-2b25. -/

namespace ResidualLogEscape6070

/-- Every nonempty witness in either registered R4 branch satisfies a
cardinality lower bound involving only its exponent and fixed numerator. -/
theorem stripped_minimum_support (a N k₀ : ℕ) (S : Finset ℕ) (hN : 0 < N)
    (hne : S.Nonempty) (hk : 1 ≤ k₀) (ha : k₀ ≤ a+1)
    (bal : (2^a+1) * (∏ p ∈ S, (1+p)) = 2^(a+1-k₀)*N*∏ p ∈ S, p) :
    (a+1).log2 - ((a+1).log2.log2 + N.log2 + 3).log2 ≤ S.card := by
  have hb := ResidualCardinality.sharp_finset_bound a N 1 k₀ S.card S hk ha
    (Nat.le_refl _) (by simpa using bal)
  simp only [pow_one] at hb
  apply minimum_support_of_closed (Finset.card_pos.mpr hne) hN
  calc
    _ ≤ S.card*(2*ResidualEffectiveBound.envelope S.card S.card N) :=
      Nat.mul_le_mul_left _ hb
    _ = 2*S.card*ResidualEffectiveBound.envelope S.card S.card N := by ac_rfl
    _ = _ := ResidualEffectiveBound.scaled_envelope S.card S.card N

/-- The same lower bound, with numerator 2c, holds before stripping
any of the factors of the odd core c. -/
theorem odd_core_minimum_support (a c : ℕ) (hc : Odd c) (S : Finset ℕ) (hne : S.Nonempty)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (a+1).log2 - ((a+1).log2.log2 + (2*c).log2 + 3).log2 ≤ S.card := by
  apply minimum_support_of_closed (Finset.card_pos.mpr hne) (Nat.mul_pos (by decide) hc.pos)
  have hb := ResidualOddCore.odd_core_closed a c S.card hc S (Nat.le_refl _) bal
  have eqn : 2 * S.card * (2*c) = 4 * S.card * c := by
    change 2 * S.card * (2*c) = (2*2) * S.card * c
    ac_rfl
  rwa [eqn]

end ResidualLogEscape6070
