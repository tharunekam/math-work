import ResidualSixUniform4d7f
import ResidualSixLow41x4d7f
import ResidualSixBandCase41x4d7f

/-! The complete sorted-support classification at numerator 41. -/

namespace ResidualEffectiveBound

theorem no_six_prime_list_41 (a : Nat) (ps : List Nat) :
    ¬ sixPrimeListResidual4d7f 41 6 a ps := by
  intro h
  have e := six_prime_list_mem_low_band (by decide) h bandSix41Value4d7f
  simp only [six_first72_41, List.not_mem_nil] at e

end ResidualEffectiveBound
