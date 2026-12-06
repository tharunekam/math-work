import W844ClosedCount
import W844SecondClosedCount
import W844SmallInput1
import W844SmallInput2

/-! Assemble all five absolute inequalities from the registered reduction using
the first three small prime counts and both certified large endpoints. -/

namespace W844AbsoluteBounds

theorem complete : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.main
    W844SmallInput1.result W844SmallInput2.result
    W844Closure.registered W844SecondClosure.registered

end W844AbsoluteBounds

#print axioms W844AbsoluteBounds.complete
