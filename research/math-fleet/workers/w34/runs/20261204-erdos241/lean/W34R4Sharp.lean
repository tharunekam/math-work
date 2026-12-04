import W34R4Rigidity
import W34Deficit

open scoped BigOperators

namespace W34R4Sharp

open W34Signed W34R4Interval W34R4Rigidity

theorem r4_le_twice_card
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    r4 A t ≤ 2 * A.card := by
  calc
    r4 A t = ∑ x ∈ A, alpha A t x := (alpha_sum A t).symm
    _ ≤ ∑ _x ∈ A, 2 :=
      Finset.sum_le_sum (fun x hx => alpha_le_two hB3 ht hx)
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

theorem shift_ne_zero
    {A : Finset ℕ} (hA : A.Nonempty) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    t ≠ 0 := by
  intro hzero
  obtain ⟨a, ha⟩ := hA
  apply ht
  apply W34Difference.mem_differenceSet.mpr
  exact ⟨a, ha, a, ha, by simp [hzero]⟩

theorem r4_ne_twice_card
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) (hA : A.Nonempty) :
    r4 A t ≠ 2 * A.card := by
  intro heq
  have hAlpha :=
    W34Deficit.all_two_of_full_sum A (alpha A t)
      (fun x hx => alpha_le_two hB3 ht hx) ((alpha_sum A t).trans heq)
  have hBeta :=
    W34Deficit.all_two_of_full_sum A (beta A t)
      (fun x hx => beta_le_two hB3 ht hx) ((beta_sum A t).trans heq)
  have hMa := W34Deficit.moment_of_all_two A (alpha A t) hAlpha
  have hMb := W34Deficit.moment_of_all_two A (beta A t) hBeta
  have hmoment := marginal_moment_identity A t
  rw [hMa, hMb, sub_self, mul_zero] at hmoment
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (shift_ne_zero hA ht)
  have hmPos : 0 < A.card := Finset.card_pos.mpr hA
  have hRPos : 0 < r4 A t := by omega
  have hRReal : (r4 A t : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hRPos)
  exact (mul_ne_zero htReal hRReal) hmoment

/-- Total deficit one would force a diagonal quadruple and t*(R+1)=0. -/
theorem r4_add_one_ne_twice_card
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    r4 A t + 1 ≠ 2 * A.card := by
  intro hodd
  have hAlphaMass : (∑ x ∈ A, alpha A t x) + 1 = 2 * A.card := by
    rw [alpha_sum]
    exact hodd
  obtain ⟨a, ha, hAlphaOne, hAlphaOther⟩ :=
    W34Deficit.unit_deficit A (alpha A t)
      (fun x hx => alpha_le_two hB3 ht hx) hAlphaMass
  have hcard :
      ((quadFiber A t).filter (fun p : Quad => p.1.1 = a)).card = 1 :=
    hAlphaOne
  have hnon :
      ((quadFiber A t).filter (fun p : Quad => p.1.1 = a)).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; decide)
  obtain ⟨⟨⟨a', b⟩, ⟨c, d⟩⟩, hp⟩ := hnon
  rcases Finset.mem_filter.mp hp with ⟨hquad, hfirst⟩
  dsimp only at hfirst
  subst a'
  rcases mem_quadFiber.mp hquad with ⟨_, hb, hc, _, hval⟩
  dsimp only at hval
  have hcd := alpha_one_neg_diag hquad hAlphaOne
  have hAlphaB := alpha_one_propagates hB3 ht hquad hAlphaOne
  have hba : b = a := by
    by_contra hba
    have htwo := hAlphaOther b hb hba
    omega
  subst b
  cases hcd
  have hBetaC := beta_one_of_pos_diag hB3 ht hquad
  have hBetaMass : (∑ x ∈ A, beta A t x) + 1 = 2 * A.card := by
    rw [beta_sum]
    exact hodd
  obtain ⟨z, _, _, hBetaOther⟩ :=
    W34Deficit.unit_deficit A (beta A t)
      (fun x hx => beta_le_two hB3 ht hx) hBetaMass
  have hcz : c = z := by
    by_contra hcz
    have htwo := hBetaOther c hc hcz
    omega
  cases hcz
  have hMa :=
    W34Deficit.moment_of_unit_deficit A (alpha A t) ha hAlphaOne hAlphaOther
  have hMb :=
    W34Deficit.moment_of_unit_deficit A (beta A t) hc hBetaC hBetaOther
  have hmoment := marginal_moment_identity A t
  rw [hMa, hMb] at hmoment
  have hvalReal :
      (a : ℝ) + (a : ℝ) - (c : ℝ) - (c : ℝ) = (t : ℝ) := by
    exact_mod_cast hval
  have hprod : (t : ℝ) * ((r4 A t : ℝ) + 1) = 0 := by
    nlinarith only [hmoment, hvalReal]
  have htReal : (t : ℝ) ≠ 0 := by
    exact_mod_cast (shift_ne_zero ⟨a, ha⟩ ht)
  have hRPos : (0 : ℝ) < (r4 A t : ℝ) + 1 := by positivity
  exact (mul_ne_zero htReal (ne_of_gt hRPos)) hprod

/-- Exact finite off-difference correction, with natural subtraction at m=0. -/
theorem r4_le_twice_card_sub_two
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) :
    r4 A t ≤ 2 * A.card - 2 := by
  have hle := r4_le_twice_card hB3 ht
  by_cases hm : A.card = 0
  · omega
  · have hA : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
    have hneFull := r4_ne_twice_card hB3 ht hA
    have hneOdd := r4_add_one_ne_twice_card hB3 ht
    omega

end W34R4Sharp
