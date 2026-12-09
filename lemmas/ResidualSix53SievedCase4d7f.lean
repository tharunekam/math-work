import ResidualSixSievedPrime4d7f
import ResidualSix53SievedValue4d7f
import ResidualSixLow53x4d7f

namespace ResidualEffectiveBound

theorem no_six_prime_list_53_sieved (a : Nat) (ps : List Nat) :
    ¬ sixPrimeListResidual4d7f 53 6 a ps := by
  intro h
  have result := mem_low_of_sieved_band4d7f (by decide) h sieved_band_53_value_4d7f
  simp only [six_first72_53, List.not_mem_nil] at result

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.no_six_prime_list_53_sieved
