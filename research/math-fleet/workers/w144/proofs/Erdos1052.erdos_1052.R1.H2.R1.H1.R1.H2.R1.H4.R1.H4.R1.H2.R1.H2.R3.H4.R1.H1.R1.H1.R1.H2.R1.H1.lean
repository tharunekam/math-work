import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

-- The parent reduction supplies wit. Its divisibility argument is credited to
-- @lettucrisp. This sibling uses the same prime witness as fleet worker w143.
-- @OjusSinghal previously proved the 83-divisibility exclusion via primes 997
-- and 499 in upstream PR #81300. Here 218166829 gives an alternative certificate
-- for this registered residue case. https://github.com/lefttosolve2/open-math-agents/pull/81300
-- Since the exponent is two modulo four, its multiple of 498 has odd quotient.

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ h4 _ _ hres _ h3 _ _ _ _ _ _ _ h83
  have h6 : 6 ∣ padicValNat 2 n :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd (by omega) h3
  have h498 : 498 ∣ padicValNat 2 n :=
    (show Nat.Coprime 6 83 by decide).mul_dvd_of_dvd_of_dvd h6 h83
  have hodd : padicValNat 2 n / 498 % 2 = 1 := by
    obtain ⟨k, hk⟩ := h498
    rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 498)]
    omega
  exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.wit hn hres
    498 218166829 (by decide) h498 hodd (by norm_num) (by decide)
    (by decide +kernel) (Or.inr (by decide))).elim
