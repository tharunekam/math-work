
/-!
# Exact semiprime criterion for an aligned descending window

This composition characterizes full-window payment inside the simultaneous
semiprime branch. It assumes the component factorizations and the complete
small-prime payment. It does not construct any common endpoint.

The first two private helpers below retain the exact proof bodies from the
kernel-checked BalancedSemiprimeWindow.v1.append.lean. The new composition uses
the separately reviewed ratio boundary, exact local valuations, and eight-prime
height theorem. Its final wrapper obtains depth from the actual reduced-factorial
alignment. One final theorem is selected for checking; copied dependencies are
not counted as additional new results.
-/

namespace Research.Erdos396.AlignedSemiprimeCriterion

open scoped BigOperators

private theorem residue_of_window_divisor {r N L j : ℕ}
    (hN : L ≤ N) (hLr : L ≤ r) (hj : j < L) (hd : r ∣ N - j) :
    N % r = j := by
  have hjN : j ≤ N := by omega
  have hjr : j < r := by omega
  calc
    N % r = ((N - j) + j) % r := by rw [Nat.sub_add_cancel hjN]
    _ = j := by simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
      Nat.mod_eq_of_lt hjr]

private theorem large_prime_payment_of_local {r N L : ℕ}
    (hN : L ≤ N) (hLr : L ≤ r)
    (hlocal : ∀ j : ℕ, j < L →
      (N - j).factorization r ≤ N.centralBinom.factorization r) :
    (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r := by
  classical
  have hnonzero : ∀ j ∈ Finset.range L, N - j ≠ 0 := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hnonzero]
  by_cases hex : ∃ j ∈ Finset.range L, r ∣ N - j
  · obtain ⟨j, hj, hd⟩ := hex
    have hrest : ∀ i ∈ Finset.range L, i ≠ j → (N - i).factorization r = 0 := by
      intro i hi hij
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdi
      have hNj := residue_of_window_divisor hN hLr (Finset.mem_range.mp hj) hd
      have hNi := residue_of_window_divisor hN hLr (Finset.mem_range.mp hi) hdi
      exact hij (hNi.symm.trans hNj)
    rw [Finset.sum_eq_single j hrest (by intro hnot; exact (hnot hj).elim)]
    exact hlocal j (Finset.mem_range.mp hj)
  · have hz : ∑ j ∈ Finset.range L, (N - j).factorization r = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hex ⟨j, hj, hd⟩
    rw [hz]
    exact Nat.zero_le _

private theorem normalized_equations {N L c p q : ℕ}
    (hN : L ≤ N) (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hterm : N + 1 - c = c * p * q) :
    N = c * p * q + (c - 1) ∧ N + 1 = c * (p * q + 1) := by
  have hNeq : N = c * p * q + (c - 1) := by omega
  refine ⟨hNeq, ?_⟩
  calc
    N + 1 = c * p * q + (c - 1) + 1 := by rw [hNeq]
    _ = c * p * q + c := by rw [Nat.add_assoc, Nat.sub_add_cancel hc1]
    _ = c * (p * q + 1) := by ring

private theorem term_pair_payment_iff {N L c p q : ℕ}
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hterm : N + 1 - c = c * p * q)
    (hratio : q < 2 * c * p) :
    ((1 ≤ N.centralBinom.factorization p ∧
      1 ≤ N.centralBinom.factorization q) ↔
      (p ≤ 2 * ((c * q) % p) ∧ q ≤ 2 * ((c * p) % q))) := by
  obtain ⟨hNeq, hnormal⟩ := normalized_equations hN hc1 hcL hterm
  have hheight := Research.Erdos396.AlignedSemiprimeHeight.depth_forces_size
    hL hdepth hc1 hcL hnormal hratio
  have hcsquare : c ^ 2 ≤ L ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hcL hcL
  have hlarge : 4 * c ^ 2 < p :=
    (Nat.mul_le_mul_left 4 hcsquare).trans_lt hheight.2.2
  have hclass := Research.Erdos396.SemiprimeExactValuation.pair_classification
    hc1 hp hq hlarge hpq hratio
  rw [← hNeq] at hclass
  exact hclass.2.2

private theorem pair_payment_of_window {N L c p q : ℕ}
    (hN : L ≤ N) (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hp : p.Prime) (hq : q.Prime)
    (hterm : N + 1 - c = c * p * q)
    (hwhole : N.descFactorial L ∣ N.centralBinom) :
    1 ≤ N.centralBinom.factorization p ∧
      1 ≤ N.centralBinom.factorization q := by
  have hj : c - 1 < L := by omega
  have hshift : N + 1 - c = N - (c - 1) := by omega
  have htermwindow : N + 1 - c ∣ N.descFactorial L := by
    rw [hshift, Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
  have hpterm : p ∣ N + 1 - c := by
    rw [hterm]
    exact ⟨c * q, by ring⟩
  have hqterm : q ∣ N + 1 - c := by
    rw [hterm]
    exact ⟨c * p, by ring⟩
  have hppow : p ^ 1 ∣ N.centralBinom := by
    simpa only [pow_one] using (hpterm.trans htermwindow).trans hwhole
  have hqpow : q ^ 1 ∣ N.centralBinom := by
    simpa only [pow_one] using (hqterm.trans htermwindow).trans hwhole
  exact ⟨(hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)).mp hppow,
    (hq.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)).mp hqpow⟩

private theorem semiprime_term_payment {N L c p q r : ℕ}
    (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hterm : N + 1 - c = c * p * q)
    (hpay : 1 ≤ N.centralBinom.factorization p ∧
      1 ≤ N.centralBinom.factorization q) (hLr : L < r) :
    (N + 1 - c).factorization r ≤ N.centralBinom.factorization r := by
  have hcnz : c ≠ 0 := by omega
  have hfact : (N + 1 - c).factorization r =
      p.factorization r + q.factorization r := by
    rw [hterm,
      Nat.factorization_mul (mul_ne_zero hcnz hp.ne_zero) hq.ne_zero,
      Finsupp.add_apply, Nat.factorization_mul hcnz hp.ne_zero,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (hcL.trans_lt hLr),
      Nat.zero_add]
  rw [hfact]
  by_cases hpr : p = r
  · subst r
    simpa [hp.factorization, hq.factorization, ne_of_gt hpq, ne_of_lt hpq]
      using hpay.1
  · by_cases hqr : q = r
    · subst r
      simpa [hp.factorization, hq.factorization, ne_of_gt hpq, ne_of_lt hpq]
        using hpay.2
    · simp [hp.factorization, hq.factorization, hpr, hqr, Ne.symm hpr, Ne.symm hqr]

/-- In the simultaneous semiprime branch, depth removes the size restriction
from the exact two-residue local classification. -/
theorem window_dvd_iff_of_depth {N L : ℕ} {p q : ℕ → ℕ}
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hsmall : ∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r)
    (hterms : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      (p c).Prime ∧ (q c).Prime ∧ L < p c ∧ p c < q c ∧
        N + 1 - c = c * p c * q c) :
    (N.descFactorial L ∣ N.centralBinom ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ L →
        q c < 2 * c * p c ∧
        p c ≤ 2 * ((c * q c) % p c) ∧
        q c ≤ 2 * ((c * p c) % q c)) := by
  constructor
  · intro hwhole c hc1 hcL
    obtain ⟨hp, hq, hLp, hpq, hterm⟩ := hterms c hc1 hcL
    have hpay := pair_payment_of_window hN hc1 hcL hp hq hterm hwhole
    have hratio : q c < 2 * c * p c := by
      by_contra h
      have hboundary : 2 * c * p c ≤ q c := by omega
      have hz := Research.Erdos396.SemiprimeRatioBoundary.larger_prime_zero_of_ratio
        hc1 hp hq (hcL.trans_lt hLp) hpq hboundary
      have hNeq := (normalized_equations hN hc1 hcL hterm).1
      rw [← hNeq] at hz
      have hpositive := hpay.2
      omega
    exact ⟨hratio, (term_pair_payment_iff hL hN hdepth hc1 hcL
      hp hq hpq hterm hratio).mp hpay⟩
  · intro hconditions
    have hnonzero : N.descFactorial L ≠ 0 := by
      rw [Nat.descFactorial_eq_prod_range]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have := Finset.mem_range.mp hj
      omega
    apply (Nat.factorization_le_iff_dvd hnonzero (Nat.centralBinom_ne_zero N)).mp
    apply Finsupp.le_def.mpr
    intro r
    by_cases hr : r.Prime
    · by_cases hrL : r ≤ L
      · exact hsmall r hr hrL
      · have hLr : L < r := by omega
        apply large_prime_payment_of_local hN (Nat.le_of_lt hLr)
        intro j hj
        have hc1 : 1 ≤ j + 1 := by omega
        have hcL : j + 1 ≤ L := by omega
        obtain ⟨hp, hq, hLp, hpq, hterm⟩ := hterms (j + 1) hc1 hcL
        obtain ⟨hratio, hpres, hqres⟩ := hconditions (j + 1) hc1 hcL
        have hpay := (term_pair_payment_iff hL hN hdepth hc1 hcL
          hp hq hpq hterm hratio).mpr ⟨hpres, hqres⟩
        have hlocal := semiprime_term_payment hc1 hcL hp hq hpq hterm hpay hLr
        have hshift : N + 1 - (j + 1) = N - j := by omega
        simpa only [hshift] using hlocal
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _

/-- Exact characterization of full-window divisibility in the semiprime branch
under the reduced-factorial alignment. Small-prime payment is explicit: depth
alone is not used as a substitute for the complete registered R4 payment. -/
theorem window_dvd_iff (N L s : ℕ) (p q : ℕ → ℕ)
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ r ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, r) ∣ N + 1)
    (hsmall : ∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r)
    (hterms : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      (p c).Prime ∧ (q c).Prime ∧ L < p c ∧ p c < q c ∧
        N + 1 - c = c * p c * q c) :
    (N.descFactorial L ∣ N.centralBinom ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ L →
        q c < 2 * c * p c ∧
        p c ≤ 2 * ((c * q c) % p c) ∧
        q c ≤ 2 * ((c * p c) % q c)) := by
  exact window_dvd_iff_of_depth hL hN
    (Research.Erdos396.MersenneAlignmentDepth.prime_power_depth
      N L s hbudget hbinary halign) hsmall hterms

end Research.Erdos396.AlignedSemiprimeCriterion
