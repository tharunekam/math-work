import W844SmallInput1
import W844SmallInput2
import W844FourthClosed
import W844FifthClosed

/-! All five absolute prime counts in the registered A247824 endpoint condition. Khai-Hoan Nguyen-Dang found the counterexample; @VestigeClub registered the endpoint problem, and @tushargupta-hy supplied the modular and segmented-sieve lemmas. @tharunekam constructed the five exact rank certificates. -/

namespace W844AllEndpoints

theorem registered : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.main W844SmallInput1.result W844SmallInput2.result W844Fourth.registered W844Fifth.registered

theorem exact_counts :
    Nat.primeCounting 28006150079 = 1217243858 ∧
    Nat.primeCounting 204778727327 = 8190661670 ∧
    Nat.primeCounting 555157672301 = 21351698638 ∧
    Nat.primeCounting 11092009835083 = 382482495196 ∧
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  ⟨W844SmallInput1.W844T4.endpoint, W844SmallInput2.W844T5.endpoint,
   W844SmallInput2.W844T6.endpoint, W844Fourth.exact_count, W844Fifth.exact_count⟩

end W844AllEndpoints

#print axioms W844AllEndpoints.registered
#print axioms W844AllEndpoints.exact_counts
