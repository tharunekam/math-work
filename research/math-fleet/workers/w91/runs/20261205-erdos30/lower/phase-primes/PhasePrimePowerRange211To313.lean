import PhasePrimeRange211To313
import PhaseInteger243
import PhaseInteger256
import PhaseInteger289
import PrimePowerIntervals

namespace W91.PhaseArchive

/-- All prime powers in this interval have an explicit fifth-site certificate. -/
theorem fifth_prime_power_range_211_313 (q : ℕ) (hlo : 211 ≤ q) (hhi : q ≤ 313)
    (hq : IsPrimePow q) :
    q ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((q-1)^2-5)) := by
  have classify : ∀ j : Fin 314, 211 ≤ j.val → IsPrimePow j.val →
      j.val.Prime ∨ j.val = 243 ∨ j.val = 256 ∨ j.val = 289 := by decide +kernel
  rcases classify ⟨q, by omega⟩ hlo hq with hp | h243 | h256 | h289
  · exact fifth_prime_range_211_313 q hlo hhi hp
  · change q = 243 at h243
    subst q
    exact P243.interval
  · change q = 256 at h256
    subst q
    exact P256.interval
  · change q = 289 at h289
    subst q
    exact P289.interval

/-- Every length in the square band for a certified order inherits the lower
bound by monotonicity. Equivalently the band is [(q−1)²−5, q²−6]. -/
theorem fifth_prime_power_square_bands (N : ℕ)
    (hlo : 211 ≤ (N+5).sqrt+1) (hhi : (N+5).sqrt+1 ≤ 313)
    (hq : IsPrimePow ((N+5).sqrt+1)) :
    (N+5).sqrt+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N) := by
  have hfit : (((N+5).sqrt+1-1)^2-5) ≤ N := by
    rw [Nat.add_sub_cancel]
    have hsq := Nat.sqrt_le' (N+5)
    omega
  exact (fifth_prime_power_range_211_313 _ hlo hhi hq).trans
    (W38.PrimePowerIntervals.max_interval_mono hfit)

end W91.PhaseArchive
