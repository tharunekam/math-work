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

/-- The exact values underlying the five registered inequalities. -/
theorem exact_counts :
    Nat.primeCounting 28006150079 = 1217243858 ∧
    Nat.primeCounting 204778727327 = 8190661670 ∧
    Nat.primeCounting 555157672301 = 21351698638 ∧
    Nat.primeCounting 11092009835083 = 382482495196 ∧
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  ⟨W844SmallInput1.W844T4.endpoint, W844SmallInput2.W844T5.endpoint,
    W844SmallInput2.W844T6.endpoint, W844Closure.exact_count, W844SecondClosure.exact_count⟩

end W844AbsoluteBounds

#print axioms W844AbsoluteBounds.complete
#print axioms W844AbsoluteBounds.exact_counts
