import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24781
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[840]? = some 24781 ∧
    ordinaryCells[840]? = some 0x7bdafb5800eb6bebb5f5a3a0fb5d6eb8debabaeb077add6d6ebafad6ebedebefad0075ba37fd7abbdadd754f6bdeb6f6f6c04f7fd7bf7ef6d7d77d6dff683fedd741bd775badbb7afaff6ffb60f75b63bebdbd8f7dfdedbef5f7dbd7bddedbfedf60d8dbab75d77ddefab41d1edaebb5def5fedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24781 0x7bdafb5800eb6bebb5f5a3a0fb5d6eb8debabaeb077add6d6ebafad6ebedebefad0075ba37fd7abbdadd754f6bdeb6f6f6c04f7fd7bf7ef6d7d77d6dff683fedd741bd775badbb7afaff6ffb60f75b63bebdbd8f7dfdedbef5f7dbd7bddedbfedf60d8dbab75d77ddefab41d1edaebb5def5fedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 24781 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24781
