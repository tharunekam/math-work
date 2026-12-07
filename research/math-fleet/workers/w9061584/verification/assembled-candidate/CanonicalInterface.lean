import W9061584.RootCase
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1

open W9061584.Search in
theorem W9061584.solution_of_checks (table : ∀ p, p.Prime → PrimeBarrier p)
    (branch : EveryBranch) (checked : ∀ e, 3 ≤ e → e ≤ 44 → checkExponent e = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1.H1 := by
  intro n bound odd abundant primitive card exp noFive excess
  exact canonical_case table branch checked ⟨bound,abundant,primitive⟩ odd card exp noFive excess
#print axioms W9061584.solution_of_checks
