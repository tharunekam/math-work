import ResidualSixPrimeSupport4d7f
import ResidualFinsetSearch6070
import ResidualSixPrimeLists4d7f

/-! Sort a finite set of genuine Mathlib primes satisfying the original Euler balance. -/

namespace ResidualEffectiveBound

theorem six_prime_list_of_finset {N k₀ a : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k₀) (h : sixPrimeResidual4d7f N k₀ a S) :
    sixPrimeListResidual4d7f N k₀ a S.sort := by
  obtain ⟨ha, size, prime, eqn⟩ := h
  have original := (sort_mem_dyadicFactorSearch_iff (fun _ => true) 6 N k₀ 0 a S hk).mpr
    ⟨ha, size, fun p _ => ⟨Nat.zero_le p, rfl⟩, eqn⟩
  obtain ⟨_, length, _, ordered, balance⟩ :=
    (mem_dyadicFactorSearch_iff _ _ _ _ _ _ _ _ hk).mp original
  refine ⟨ha, length, ?_, ordered, balance⟩
  intro p mem
  obtain ⟨hp, odd⟩ := prime p (by simpa using mem)
  have lower := hp.two_le
  exact ⟨by omega, hp.mod_two_eq_one_iff_ne_two.mpr odd, hp.eq_one_or_self_of_dvd⟩

end ResidualEffectiveBound
