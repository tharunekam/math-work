import ResidualSixUniform4d7f
import ResidualSixLow31x4d7f
import ResidualSixBandCase31x4d7f

/-! The complete sorted-support classification at numerator 31. -/

namespace ResidualEffectiveBound

theorem no_six_prime_list_31 (a : Nat) (ps : List Nat) :
    ¬ sixPrimeListResidual4d7f 31 5 a ps := by
  intro h
  have e := six_prime_list_mem_low_band (by decide) h bandSix31Value4d7f
  simp only [six_first72_31, List.not_mem_nil] at e

end ResidualEffectiveBound
