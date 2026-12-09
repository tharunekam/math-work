import ResidualSixPrimeLists4d7f
import ResidualSixBandSound4d7f

/-! Combine the low enumeration and the dyadic exclusion for genuine prime supports. -/

namespace ResidualEffectiveBound

theorem six_prime_list_mem_low_band {N k₀ a : Nat} {ps : List Nat}
    (hk : 1 ≤ k₀) (h : sixPrimeListResidual4d7f N k₀ a ps)
    (cert : bandSix4d7f (2^72) 6 (2^(k₀-1)) N 3 = true) :
    (a, ps) ∈ (List.range 72).flatMap (sixSlice4d7f N k₀) := by
  by_cases below : a < 72
  · exact six_list_mem_below h below
  obtain ⟨ha, len, prime, order, balance⟩ := h
  have scale : (2:Nat)^72 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  exact False.elim (exclude_six_band4d7f (Nat.pow_pos (by decide)) (by decide) scale len
    (fun p hp => six_allowed_of_odd_prime (prime p hp)) order
    (six_coprime_of_odd_prime_list ps prime order) ((residual_dyadic_balance_iff hk ha).mp balance) cert)

end ResidualEffectiveBound
