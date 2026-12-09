import HigherWitnessAtTwentyFour
import HigherWitnessAtTwentyFive

namespace WilsonHigher

theorem registered_remainder :
    OMA.R_oeis_a059958_R1_H2_R1.H3 ↔ ∀ n : ℕ, 26 ≤ n → AtLevel n :=
  tail_after_two Wilson25Core.wilson_at_twenty_four Wilson26Core.wilson_at_twenty_five

#print axioms registered_remainder
end WilsonHigher
