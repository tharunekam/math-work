import W844LocalWindows
import W844Lower94
import W844Lower590
import W844Lower10425

/-! The four inputs are the original public proofs of the three smaller global
bounds and all local difference tests. The remaining five absolute endpoint
bounds suffice for every residual rank in the registered counterexample. -/

namespace W844AllResidualRanks

theorem of_last_five
    (five : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4) :
    OMA.R_OeisA247824_conjecture_2_R2.H4 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1.main
    (OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.main
      W844Lower94.result W844Lower590.result W844Lower10425.result five)
    W844LocalWindows.result

end W844AllResidualRanks

#print axioms W844AllResidualRanks.of_last_five
