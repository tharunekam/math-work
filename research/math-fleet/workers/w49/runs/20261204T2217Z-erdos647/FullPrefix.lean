import FormalConjectures.ErdosProblems.«647»
import SmallExclusion
import LowerWheelCover
import BoundedExclusion

/-! The canonical Erdős 647 inequality fails at every endpoint from 25 through 2·10¹³. The original existence question therefore reduces to endpoints above this verified prefix. -/

open ArithmeticFunction.sigma

namespace W49.FrontierInterval

/-- Every endpoint in the contiguous interval from 25 through 2·10¹³ fails
the exact inequality of Erdős 647. -/
theorem no_solution_upto_two_times_ten_pow_thirteen :
    ∀ n : ℕ, 24 < n → n ≤ 20000000000000 →
      ¬ (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 := by
  intro n h24 hmax
  by_cases small : n ≤ 97368
  · exact W49.SmallExclusion.no_solution_upto_97368 n h24 small
  by_cases high : 10000000000000 < n
  · exact doubling_interval_exclusion n high hmax
  intro good
  have shifted := (W49.FrontierWheelMath.good_iff_shift n).mp good
  have pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2 := by
    intro k hk hkn
    simpa only [ArithmeticFunction.sigma_zero_apply] using shifted k hk hkn.le
  obtain ⟨t, rfl⟩ := necessary_wheel (by omega : 97368 < n) pass
  exact W49.LowerWheelCover.wheel_prefix_exclusion (t := t) (by omega) (by omega) good

/-- The remaining search after discharging this finite part of the existential. -/
theorem root_iff_above_verified_prefix :
    (type_of% @Erdos647.erdos_647) ↔
      ∃ n > 20000000000000, (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 := by
  constructor
  · rintro ⟨n, h24, good⟩
    refine ⟨n, ?_, good⟩
    by_contra! small
    exact no_solution_upto_two_times_ten_pow_thirteen n h24 small good
  · rintro ⟨n, hn, good⟩
    exact ⟨n, by omega, good⟩

#print axioms W49.FrontierInterval.no_solution_upto_two_times_ten_pow_thirteen
#print axioms W49.FrontierInterval.root_iff_above_verified_prefix

end W49.FrontierInterval
