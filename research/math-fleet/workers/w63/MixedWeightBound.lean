import Mathlib

/-!
# Adjusted reciprocal mass of mixed odd moduli

Removing one base-`p` digit at each prime-power level gives the denominator
`∏ (p - 1)`, with prime factors counted with multiplicity. This file bounds
the reciprocal sum for at most 38 distinct odd moduli with two or more prime factors
of different values.
-/

open scoped BigOperators

namespace Erdos7Research

/-- Each prime factor, counted with multiplicity, leaves p - 1 admissible digits. -/
def adjustedDenominator (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (fun p => p - 1)).prod

/-- A second distinct prime factor is detected by comparing with the least prime factor. -/
def mixedModulus (n : ℕ) : Bool :=
  n.primeFactorsList.any (fun p => p != n.minFac)

private theorem factorListBounds (ps : List ℕ) :
    (∀ p ∈ ps, 3 ≤ p) →
      2 ^ ps.length ≤ (ps.map (fun p => p - 1)).prod ∧
      ps.prod * 2 ^ ps.length ≤ (ps.map (fun p => p - 1)).prod * 3 ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro hall
    have hp := hall p (by simp)
    obtain ⟨lower, ratio⟩ := ih (fun q hq => hall q (by simp [hq]))
    have h₁ : 2 ≤ p - 1 := by omega
    have h₂ : p * 2 ≤ (p - 1) * 3 := by omega
    constructor
    · simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ,
        mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul h₁ lower
    · simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ,
        mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul h₂ ratio

/-- If the adjusted denominator is below 96, the ordinary odd modulus is below 1100.
This keeps the explicit kernel computation small. -/
theorem small_adjusted_modulus {n : ℕ} (hodd : n % 2 = 1)
    (hsmall : adjustedDenominator n < 96) : n < 1100 := by
  have hall : ∀ p ∈ n.primeFactorsList, 3 ≤ p := by
    intro p hp
    have h₂ := (Nat.prime_of_mem_primeFactorsList hp).two_le
    by_contra! h
    have heq : p = 2 := by omega
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    rw [heq] at hd
    omega
  obtain ⟨lower, ratio⟩ := factorListBounds n.primeFactorsList hall
  change 2 ^ n.primeFactorsList.length ≤ adjustedDenominator n at lower
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at ratio
  change n * 2 ^ n.primeFactorsList.length ≤ adjustedDenominator n * 3 ^ n.primeFactorsList.length at ratio
  have hlen : n.primeFactorsList.length ≤ 6 := by
    by_contra! h
    have hpow : (2 : ℕ) ^ 7 ≤ 2 ^ n.primeFactorsList.length := by gcongr <;> omega
    norm_num at hpow
    omega
  generalize n.primeFactorsList.length = k at ratio hlen
  interval_cases k <;> norm_num at ratio <;> omega

private def lowModuli : Finset ℕ :=
  {15, 21, 33, 35, 39, 45, 51, 55, 57, 63, 65, 69, 75, 77, 85, 87, 91, 93, 95,
   99, 105, 111, 115, 117, 123, 129, 135, 141, 147, 153, 165, 171, 189, 207, 225,
   297, 405}

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
/-- Finite census for the strictly larger-than-1/96 weights of mixed odd moduli. -/
private theorem low_census :
    (Finset.range 1100).filter (fun n =>
      n % 2 = 1 ∧ mixedModulus n = true ∧ adjustedDenominator n < 96) = lowModuli := by
  decide +kernel

private theorem mem_low_of_small {n : ℕ} (ho : n % 2 = 1) (hm : mixedModulus n = true)
    (hs : adjustedDenominator n < 96) : n ∈ lowModuli := by
  rw [← low_census]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small_adjusted_modulus ho hs), ho, hm, hs⟩

private def excess (n : ℕ) : ℚ :=
  max (1 / (adjustedDenominator n : ℚ) - 1 / 96) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem excess_total : ∑ n ∈ lowModuli, excess n = (770353 : ℚ) / 1275120 := by
  decide +kernel

/-- Uniform upper bound for the adjusted reciprocal mass of any 38 distinct mixed
odd moduli. Comparing with a constant 1/96 leaves only 37 positive excesses. -/
theorem mixed_mass_of_card_le_38 (s : Finset ℕ)
    (hodd : ∀ n ∈ s, n % 2 = 1) (hmixed : ∀ n ∈ s, mixedModulus n = true)
    (hcard : s.card ≤ 38) :
    ∑ n ∈ s, (1 : ℚ) / (adjustedDenominator n : ℚ) ≤ 79693 / 79695 := by
  have outside_zero : ∀ n ∈ s, n ∉ lowModuli → excess n = 0 := by
    intro n hn hnlow
    have hd : 96 ≤ adjustedDenominator n := by
      by_contra! h
      exact hnlow (mem_low_of_small (hodd n hn) (hmixed n hn) h)
    have hq : (96 : ℚ) ≤ (adjustedDenominator n : ℚ) := by exact_mod_cast hd
    exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) hq))
  have hsum : ∑ n ∈ s, excess n ≤ ∑ n ∈ lowModuli, excess n := by
    calc
      ∑ n ∈ s, excess n = ∑ n ∈ s ∩ lowModuli, excess n := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro n hn hni
        exact outside_zero n hn (fun h => hni (Finset.mem_inter.mpr ⟨hn, h⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun i _ _ => le_max_right _ _)
  have hcardq : (s.card : ℚ) ≤ 38 := by exact_mod_cast hcard
  calc
    ∑ n ∈ s, (1 : ℚ) / (adjustedDenominator n : ℚ) ≤ ∑ n ∈ s, (1 / 96 + excess n) := by
      apply Finset.sum_le_sum
      intro n _
      have h := le_max_left ((1 : ℚ) / (adjustedDenominator n : ℚ) - 1 / 96) 0
      unfold excess
      linarith
    _ = (s.card : ℚ) * (1 / 96) + ∑ n ∈ s, excess n := by
      rw [Finset.sum_add_distrib]
      simp [nsmul_eq_mul]
    _ ≤ 79693 / 79695 := by
      rw [excess_total] at hsum
      linarith

#print axioms Erdos7Research.small_adjusted_modulus
#print axioms Erdos7Research.mixed_mass_of_card_le_38

end Erdos7Research

