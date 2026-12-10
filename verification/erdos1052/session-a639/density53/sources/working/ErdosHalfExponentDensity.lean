import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1
import BinaryOddDivisorClasses

/-!
# Density of realized binary half-exponents

For unitary-perfect numbers with unique repeated odd prime 53 and binary
valuation congruent to 2 modulo 4, the canonical divisor restrictions imply
that their realized odd half-exponents form a set of natural density zero.
-/

namespace BinaryCofactorDensity

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (five_dvd fac_one mem_pf pair_dvd odd_dvd seed_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd divisor_mod8 no53)

/-- @lettucrisp's ordinary-prime residue argument in upstream PR #51516
    (blob d4d484f850bae90c8f1949b38ccec57ce7ac4281, lines 146–182). -/
private theorem ordinary_mod_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (h4 : padicValNat 2 n % 4 = 2) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 := by
  have hn : n ≠ 0 := h.2.ne'
  have hb : 1 + 2 ^ padicValNat 2 n ∣ n := by
    rw [add_comm 1]
    exact two_pow_add_one_dvd h (by omega)
  have f5 : 5 ∣ n := (five_dvd h4).trans hb
  have h5pf := mem_pf hn (by norm_num) f5
  have v5 : n.factorization 5 = 1 := fac_one hn hS h5pf (by norm_num) (by norm_num)
  have no9 : ¬ 9 ∣ n := by
    intro h9
    exact absurd ((hS 3).mp ⟨by norm_num, by norm_num, by simpa using h9⟩) (by norm_num)
  intro p hp p2 p3 p5 pz
  have hpr := Nat.prime_of_mem_primeFactors hp
  have vp : n.factorization p = 1 := fac_one hn hS hp p2 pz
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact p3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp this).symm
  by_contra hne
  have hp2 : 3 ∣ p + 1 := by omega
  have hpair := pair_dvd h h5pf hp (Ne.symm p5)
  rw [v5, vp] at hpair
  have h18 : 9 ∣ (1 + 5 ^ 1) * (1 + p ^ 1) := by
    rw [pow_one, pow_one, show 1 + p = p + 1 by ring]
    exact mul_dvd_mul (by norm_num : 3 ∣ 1 + 5) hp2 |>.trans (by norm_num [mul_comm])
  exact no9 (odd_dvd (by norm_num) (h18.trans hpair))

/-- @lettucrisp proved the Aurifeuillian divisor theorem and the order-52
    obstruction in upstream PR #82358 (blob 9ec6e8af63b73520a1a6461baa0f7873d8d3c21d).
    The (13,1613) witness comes from the certified sieve in their PR #51516. -/
theorem allowed_half_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (h4 : padicValNat 2 n % 4 = 2) : allowedDivisors (padicValNat 2 n / 2) := by
  have hres := ordinary_mod_three h hS h4
  have h13 : ¬ 13 ∣ padicValNat 2 n := by
    intro hd
    have hseed : 1613 ∣ 1 + 2 ^ padicValNat 2 n :=
      (by decide : 1613 ∣ 2 ^ (2 * 13 : ℕ) + 1).trans (seed_dvd h4 (by decide) hd)
    have hb : 1 + 2 ^ padicValNat 2 n ∣ n := by
      rw [add_comm 1]
      exact two_pow_add_one_dvd h (by omega)
    have hq := mem_pf h.2.ne' (by norm_num) (hseed.trans hb)
    exact (by decide : ¬ (1613 : ℕ) % 3 = 1)
      (hres 1613 hq (by decide) (by decide) (by decide) (by decide))
  exact fun _ hd => divisor_mod8 h h4 hres (no53 h13) hd

/-- Indicator of the odd half-exponents realized by the 53-kernel family. -/
noncomputable def realizedHalf (m : ℕ) : Bool := by
  classical
  exact decide (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) ∧
    padicValNat 2 n = 2 * m ∧ m % 2 = 1)

/-- The set of realized odd half-exponents has natural density zero. -/
theorem realized_half_density_zero :
    ∀ k : ℕ, ∃ T : ℕ, ∀ X ≥ T, k * ((List.range X).filter realizedHalf).length ≤ X := by
  apply admissible_density_zero
  intro m hm
  classical
  simp only [realizedHalf, decide_eq_true_eq] at hm
  obtain ⟨n, h, hS, he, hm⟩ := hm
  have h4 : padicValNat 2 n % 4 = 2 := by omega
  have half : padicValNat 2 n / 2 = m := by omega
  simpa only [half] using allowed_half_exponent h hS h4

#print axioms realized_half_density_zero

end BinaryCofactorDensity
