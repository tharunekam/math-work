import WilsonAtTwentyFive
import HigherWitnessCriterion

namespace WilsonHigher

theorem registered_witness_at_twenty_five : AtLevel 25 :=
  atLevel_of_wilson 25 Wilson26Core.wilson_at_twenty_five

#print axioms registered_witness_at_twenty_five
end WilsonHigher
