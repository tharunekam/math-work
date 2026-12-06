import W844InputPart1
import W844InputPart2
import W844InputPart4
import W844InputWindow1
import W844InputWindow2
import W844InputWindow3
import W844InputWindow4
import W844ExactEndpoint

/-! Full first large endpoint, using the seven original arithmetic certificates.
The signed table and sieve proofs preserve @tushargupta-hy's construction.
@VestigeClub gave the endpoint reduction for Khai-Hoan Nguyen-Dang's counterexample.
@tharunekam certified the absolute contributions and four clipped windows. -/

namespace W844Closure

theorem middle : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.main W844InputWindow1.result W844InputWindow2.result
    W844InputWindow3.result W844InputWindow4.result

theorem registered : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.main W844InputPart1.result W844InputPart2.result middle W844InputPart4.result

theorem exact_count : Nat.primeCounting 11092009835083 = 382482495196 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.exact_absolute W844InputPart1.result W844InputPart2.result middle W844InputPart4.result

end W844Closure

#print axioms W844Closure.registered
#print axioms W844Closure.exact_count
