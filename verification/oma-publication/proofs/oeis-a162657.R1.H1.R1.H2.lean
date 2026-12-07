import OMAReductions.R_oeis_a162657_R1_H1_R1

-- Reuses the upstream-proved divisor-sum bridge from the parent reduction.
-- This closes only H2; the three-prime-factor core remains open.
theorem OMA.solution : OMA.R_oeis_a162657_R1_H1_R1.H2 := by
  exact OMA.R_oeis_a162657_R1.sigma_eq
