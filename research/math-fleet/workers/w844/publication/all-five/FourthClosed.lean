import W844FourthInputPart1
import W844FourthInputPart2
import W844FourthInputPart4
import W844FourthInputWindow1
import W844FourthInputWindow2
import W844FourthInputWindow3
import W844FourthInputWindow4
import W844FourthArithmetic

/-! Full first large endpoint, using the seven original arithmetic certificates.
The signed table and sieve proofs preserve @tushargupta-hy's construction.
@VestigeClub gave the endpoint reduction for Khai-Hoan Nguyen-Dang's counterexample.
@tharunekam certified the absolute contributions and four clipped windows. -/

namespace W844Fourth

theorem middle : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.main W844FourthInputWindow1.result W844FourthInputWindow2.result
    W844FourthInputWindow3.result W844FourthInputWindow4.result

theorem registered : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.main W844FourthInputPart1.result W844FourthInputPart2.result middle W844FourthInputPart4.result

theorem exact_count : Nat.primeCounting 11092009835083 = 382482495196 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.exact_absolute W844FourthInputPart1.result W844FourthInputPart2.result middle W844FourthInputPart4.result

end W844Fourth

#print axioms W844Fourth.registered
#print axioms W844Fourth.exact_count
