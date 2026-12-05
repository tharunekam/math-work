import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1

/-!
@OjusSinghal proved the 397-to-199 exclusion for 11 in `odd_sieve_extra`
(upstream PR #81300). This specializes that argument using the registered parent.

A factor 11 in the two-adic valuation gives the prime divisor 397 of `2^22+1`.
Only 53 may occur twice among the odd prime divisors. Thus 397 occurs once,
and its unitary divisor factor 398 forces 199 to divide the perfect number.
This contradicts the restriction on prime divisors congruent to four modulo five.
The proof uses `seed_dvd`, `fac_one`, `single_dvd` and `odd_dvd` from the
ancestor reduction and the two-power divisibility lemma credited to @lettucrisp.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have ha : 0 < padicValNat 2 n := by omega
  have hpower : 1 + 2 ^ padicValNat 2 n ∣ n := by
    simpa only [Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1.two_pow_add_one_dvd hn ha
  have h397 : 397 ∈ n.primeFactors := by
    apply mem_pf hn.2.ne' (by norm_num)
    exact (show (397 : ℕ) ∣ 2 ^ (2 * 11) + 1 by decide).trans
      ((seed_dvd ha4 (by decide : 11 % 2 = 1) h11).trans hpower)
  have hfactor := single_dvd hn h397
  rw [fac_one hn.2.ne' hS h397 (by decide) (by decide), pow_one] at hfactor
  have h199 : 199 ∣ n := odd_dvd (by decide)
    ((show (199 : ℕ) ∣ 1 + 397 by decide).trans hfactor)
  have hexcluded := (hres 199 (mem_pf hn.2.ne' (by norm_num) h199)
    (by decide) (by decide) (by decide) (by decide)).2
  exact (hexcluded (by decide)).elim
