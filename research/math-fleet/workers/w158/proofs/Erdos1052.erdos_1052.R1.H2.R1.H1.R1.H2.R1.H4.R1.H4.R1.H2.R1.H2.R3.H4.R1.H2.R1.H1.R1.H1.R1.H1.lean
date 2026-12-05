import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H1_R1

-- Credit: @tharunekam
-- The factor chain from 397 to 199 also appears in @adammcarter’s e2_class_22.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (fac_one mem_pf odd_dvd seed_dvd single_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1 (two_pow_add_one_dvd)

/-- A factor of `2^22 + 1` forces the simple prime 397 into `n`. Its successor
then forces 199, contradicting the restriction on prime divisors modulo 5. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have hseed := seed_dvd ha4 (by decide : 11 % 2 = 1) h11
  rw [Nat.add_comm 1] at hseed
  have hpow := two_pow_add_one_dvd hn (by omega)
  have hd : 397 ∣ 2 ^ (2 * 11) + 1 := by decide +kernel
  have hp := mem_pf hn.2.ne' (by decide +kernel : Nat.Prime 397) ((hd.trans hseed).trans hpow)
  have hv := fac_one hn.2.ne' hS hp (by decide) (by decide)
  have h398 : 398 ∣ 2 * n := by simpa only [hv, pow_one] using single_dvd hn hp
  have h199 := odd_dvd (by decide : Nat.Coprime 199 2) ((by decide : 199 ∣ 398).trans h398)
  have hbad := (hres 199 (mem_pf hn.2.ne' (by decide +kernel) h199)
    (by decide) (by decide) (by decide) (by decide)).2
  exact (hbad (by decide)).elim
