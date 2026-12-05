import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

/-!
@OjusSinghal previously excluded 83 in `odd_sieve_extra` using 997 and 499
(upstream PR #81300). This specialization uses a different prime certificate.

The parent reduction excludes prime factors in residue class four modulo five.
For `83 ∣ a`, `3 ∣ a` and `a ≡ 2 (mod 4)`, the odd multiple of 498 in the
exponent forces the forbidden prime 218166829 to divide `2 ^ a + 1`.
We apply the parent reduction's `wit` lemma and its unitary-perfect divisibility
argument, credited there to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ ha4 _ _ hres _ ha3 _ _ _ _ _ _ _ ha83
  exact (wit hn hres 498 218166829 (by norm_num) (by omega) (by omega)
    (by norm_num) (by norm_num) (by decide +kernel) (Or.inr (by decide))).elim
