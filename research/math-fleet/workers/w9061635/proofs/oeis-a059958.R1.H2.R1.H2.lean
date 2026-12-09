import OMAReductions.R_oeis_a059958_R1_H2_R1

/- The bounded prime-support search and soundness theorem are from the registered
reduction, which credits @anywheredoor's sorted-product pruning argument. -/
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059958_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a059958_R1_H2_R1.H2
  decide +kernel
