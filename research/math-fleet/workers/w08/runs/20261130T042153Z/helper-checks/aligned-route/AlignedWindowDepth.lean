import Mathlib

/-!
Prime-power depth supplies the explicit normalized-alignment interface.

For each small prime p, it suffices that some power p^a dividing N + 1
exceeds the entire window width L. The exponent may depend on p. This is the
depth condition available from the deep Mersenne alignment, and does not
replace it with the different uniform-exponent condition p^L ∣ N + 1.
-/

namespace Research.Erdos396.AlignedWindowDepth

/-- Sufficient prime-power depth gives the exact quotient factorization and
all the prime-times-index divisibilities used by the aligned-window obstruction. -/
theorem normalized_alignment (N L : ℕ) (hL : 3 ≤ L)
    (hdepth : ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      N + 1 = c * ((N + 1) / c - 1 + 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) := by
  have halign (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : p * c ∣ N + 1 := by
    apply (Nat.factorization_prime_le_iff_dvd
      (mul_ne_zero hp.ne_zero (by omega : c ≠ 0)) (by omega : N + 1 ≠ 0)).mp
    intro q hq
    rw [Nat.factorization_mul hp.ne_zero (by omega : c ≠ 0), Finsupp.add_apply]
    by_cases hqL : q ≤ L
    · obtain ⟨a, hqa, hLa⟩ := hdepth q hq hqL
      have hcval : c.factorization q < a := by
        by_contra hnot
        have hdiv : q ^ a ∣ c :=
          (hq.pow_dvd_iff_le_factorization (by omega : c ≠ 0)).mpr (by omega)
        have hle : q ^ a ≤ c := Nat.le_of_dvd (by omega) hdiv
        omega
      have hpval : p.factorization q ≤ 1 := by
        rw [hp.factorization]
        simp only [Finsupp.single_apply]
        split_ifs <;> omega
      have hNval : a ≤ (N + 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization (by omega : N + 1 ≠ 0)).mp hqa
      omega
    · have hqnp : ¬ q ∣ p := by
        intro hdiv
        have hle : q ≤ p := Nat.le_of_dvd hp.pos hdiv
        omega
      have hqnc : ¬ q ∣ c := by
        intro hdiv
        have hle : q ≤ c := Nat.le_of_dvd (by omega) hdiv
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hqnp,
        Nat.factorization_eq_zero_of_not_dvd hqnc]
      exact Nat.zero_le _
  refine ⟨?_, halign⟩
  intro c hc1 hcL
  have hcdiv : c ∣ N + 1 :=
    (Nat.dvd_mul_left c 2).trans (halign c hc1 hcL 2 Nat.prime_two (by omega))
  have hmul : c * ((N + 1) / c) = N + 1 := Nat.mul_div_cancel' hcdiv
  have hquot : 1 ≤ (N + 1) / c := by
    by_contra hnot
    have hz : (N + 1) / c = 0 := by omega
    rw [hz, Nat.mul_zero] at hmul
    omega
  have hpred : (N + 1) / c - 1 + 1 = (N + 1) / c := by omega
  rw [hpred]
  exact hmul.symm

end Research.Erdos396.AlignedWindowDepth
