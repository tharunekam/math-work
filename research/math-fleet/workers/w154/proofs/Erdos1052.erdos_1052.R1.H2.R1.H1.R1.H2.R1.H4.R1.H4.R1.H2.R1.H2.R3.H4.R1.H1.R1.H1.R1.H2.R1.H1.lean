import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

-- Credit: @tharunekam
/-! Exclude the branch `83 ∣ v₂(n)` via a forbidden prime divisor of `2^166 + 1`.
The residue-class factor lemma and forbidden-witness lemma are from the registered ancestors. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

/-- A divisor congruent to 2 modulo 3 supplies a forbidden prime. Coprimality with `53!`
proves that prime exceeds 53 without assuming primality of the displayed divisor. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ _ _ h83
  obtain ⟨q, hq, hdiv, hmod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 46202197673 (by decide +kernel)
  have hcop : Nat.gcd 46202197673 (Nat.factorial 53) = 1 := by decide +kernel
  have hbig : 53 < q := by
    by_contra! hle
    have h := Nat.dvd_gcd hdiv (Nat.dvd_factorial hq.pos hle)
    rw [hcop] at h
    exact hq.not_dvd_one h
  have hfactor : 46202197673 ∣ 2 ^ 166 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact (wit hn hres 166 q (by decide +kernel) (by omega) (by omega)
    hq hbig (Nat.mod_eq_zero_of_dvd (hdiv.trans hfactor)) (Or.inl (by omega))).elim
