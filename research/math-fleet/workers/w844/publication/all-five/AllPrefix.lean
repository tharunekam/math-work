import W844SmallInput1
import W844SmallInput2
import W844FourthClosed

/-! The first four exact counts and the earlier endpoints of the canonical A247824 family. -/

namespace W844AllPrefix

theorem registered (last : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H4) : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.main W844SmallInput1.result W844SmallInput2.result W844Fourth.registered last

theorem first_four :
    Nat.primeCounting 28006150079 = 1217243858 ∧
    Nat.primeCounting 204778727327 = 8190661670 ∧
    Nat.primeCounting 555157672301 = 21351698638 ∧
    Nat.primeCounting 11092009835083 = 382482495196 :=
  ⟨W844SmallInput1.W844T4.endpoint, W844SmallInput2.W844T5.endpoint,
   W844SmallInput2.W844T6.endpoint, W844Fourth.exact_count⟩

end W844AllPrefix

#print axioms W844AllPrefix.registered
#print axioms W844AllPrefix.first_four
