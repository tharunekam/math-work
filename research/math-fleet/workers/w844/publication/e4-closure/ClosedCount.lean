import W844FifthBinding
import W844JoinedBoth

/-! Combine the two original joined-window computations with the five other certified inputs. The counterexample is due to Khai-Hoan Nguyen-Dang. The original prime-count machinery is due to @tushargupta-hy, its endpoint reduction to @VestigeClub, and the absolute contributions and interval calculations to @tharunekam. -/

namespace W844Fifth

theorem registered : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H4 := (close W844JoinedValues.both).1

theorem exact_count : Nat.primeCounting 30110134441897 = 1003670521508 :=
  (close W844JoinedValues.both).2

end W844Fifth

#print axioms W844Fifth.registered
#print axioms W844Fifth.exact_count
