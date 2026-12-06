import W844ResidualInputBridge
import W844AllEndpoints

/-! All 82 residual candidates in the forward/backward rank reduction. -/

namespace W844AllResidualRanks

theorem registered : OMA.R_OeisA247824_conjecture_2_R2.H4 :=
  of_last_five W844AllEndpoints.registered

theorem conjecture_of_rank_and_trajectories
    (rank : OMA.R_OeisA247824_conjecture_2_R2.H1)
    (forward : OMA.R_OeisA247824_conjecture_2_R2.H2)
    (backward : OMA.R_OeisA247824_conjecture_2_R2.H3) :
    type_of% @OeisA247824.conjecture_2 :=
  OMA.R_OeisA247824_conjecture_2_R2.main rank forward backward registered

end W844AllResidualRanks

#print axioms W844AllResidualRanks.registered
#print axioms W844AllResidualRanks.conjecture_of_rank_and_trajectories
