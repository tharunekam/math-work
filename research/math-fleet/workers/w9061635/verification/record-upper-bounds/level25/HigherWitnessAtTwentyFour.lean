import WilsonAtTwentyFour
import HigherWitnessCriterion

namespace WilsonHigher

theorem registered_witness_at_twenty_four : AtLevel 24 :=
  atLevel_of_wilson 24 Wilson25Core.wilson_at_twenty_four

#print axioms registered_witness_at_twenty_four
end WilsonHigher
