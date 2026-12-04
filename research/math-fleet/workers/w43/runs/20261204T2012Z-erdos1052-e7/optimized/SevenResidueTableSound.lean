import SevenResiduePotential
import SevenResidueTableData
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
Soundness of the modulus-1155 coefficient table for prime path edges.
The finite certificate is checked in `SevenResidueTableData`; the generic
positive-denominator step is `SevenResiduePotential.coefficientWeight_step`.
The accepted path-product framework is credited to the Erdos1052 reductions
and @nocluetoday PR #52334. This module proves the local bounds and edge;
it does not assert a completed search certificate or the catalog target.
-/

open SevenResidueTableData SevenResiduePotential

namespace SevenResidueTableSound

abbrev RowsValid := ∀ r, r < modulus → rowGuard r = true

def alphaAt (r : ℕ) : ℚ := (numerator r : ℚ) / (denominator : ℚ)

def coefficient (q : ℕ) : ℚ :=
  if unit (q % modulus) then alphaAt (q % modulus) else 1

def weight (q : ℕ) : ℚ := coefficientWeight (q : ℚ) (coefficient q)

private theorem denom_pos : (0 : ℚ) < (denominator : ℚ) := by decide

private theorem row_parts (rows : RowsValid) {r : ℕ} (hr : r < modulus)
    (hu : unit r = true) :
    (2 * denominator ≤ cutoff * numerator r ∧ numerator r ≤ denominator) ∧
      (List.range cutoff).all (edgeGuard r) = true := by
  have h := rows r hr
  simpa only [rowGuard, hu, if_true, Bool.and_eq_true, decide_eq_true_eq] using h

theorem alphaAt_bounds (rows : RowsValid) {r : ℕ} (hr : r < modulus)
    (hu : unit r = true) : 2 / 16 ≤ alphaAt r ∧ alphaAt r ≤ 1 := by
  obtain ⟨⟨hl,hh⟩,_⟩ := row_parts rows hr hu
  have hcast : (2 : ℚ) * denominator ≤ 16 * (numerator r : ℚ) := by
    change 2 * denominator ≤ 16 * numerator r at hl
    exact_mod_cast hl
  have hcast' : (numerator r : ℚ) ≤ denominator := by exact_mod_cast hh
  unfold alphaAt
  constructor
  · rw [le_div_iff₀ denom_pos]
    linarith only [hcast]
  · rw [div_le_iff₀ denom_pos, one_mul]
    exact hcast'

private theorem checked_finite_edge (rows : RowsValid) {r m : ℕ}
    (hr : r < modulus) (hu : unit r = true) (hm : 2 ≤ m)
    (hmE : m % 2 = 0) (hmK : m < cutoff)
    (hsu : unit (successor r m) = true) :
    1 + alphaAt (successor r m) ≤ (m : ℚ) * alphaAt r := by
  have h := List.all_eq_true.mp (row_parts rows hr hu).2 m (List.mem_range.mpr hmK)
  have hnat : denominator + numerator (successor r m) ≤ m * numerator r := by
    simpa [edgeGuard, Nat.not_lt.mpr hm, hmE, hsu] using h
  have hrat : (denominator : ℚ) + numerator (successor r m) ≤ m * (numerator r : ℚ) := by
    exact_mod_cast hnat
  unfold alphaAt
  rw [← mul_div_assoc, le_div_iff₀ denom_pos, add_mul, div_mul_cancel₀ _ denom_pos.ne', one_mul]
  exact hrat

private theorem residue_lt (q : ℕ) : q % modulus < modulus :=
  Nat.mod_lt _ (by decide)

theorem coefficient_bounds (rows : RowsValid) (q : ℕ) :
    0 ≤ coefficient q ∧ coefficient q ≤ 1 := by
  unfold coefficient
  split_ifs with hu
  · obtain ⟨hl,hh⟩ := alphaAt_bounds rows (residue_lt q) hu
    exact ⟨le_trans (by norm_num : (0 : ℚ) ≤ 2 / 16) hl, hh⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem weight_bounds_of_rows (rows : RowsValid) {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  coefficientWeight_bounds (by exact_mod_cast hq) (coefficient_bounds rows q).1
    (coefficient_bounds rows q).2

theorem weight_of_nonunit {q : ℕ} (hq : unit (q % modulus) = false) :
    weight q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  simp only [weight, coefficient, hq, Bool.false_eq_true, if_false, coefficientWeight]

private theorem unit_of_prime_large {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    unit (p % modulus) = true := by
  have hnd : ¬ p ∣ modulus := by
    intro hd
    change p ∣ (3 * 5 * 7 * 11 : ℕ) at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 3) h).trans (by decide))
        · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide))
      · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 7) h).trans (by decide))
    · exact (not_le_of_gt (show 12 < p from hp13)) ((Nat.le_of_dvd (by decide : 0 < 11) h).trans (by decide))
  have hc : Nat.Coprime p modulus := hp.coprime_iff_not_dvd.mpr hnd
  apply beq_iff_eq.mpr
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

private theorem unit_prime_at_least_seven {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hu : unit (q % modulus) = true) : 7 ≤ q := by
  have hne5 : q ≠ 5 := by rintro rfl; exact (by decide : ¬ unit (5 % modulus) = true) hu
  have hne6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
  omega

private theorem even_quotient {q p : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p + 1) :
    ∃ m, 2 ≤ m ∧ m % 2 = 0 ∧ p + 1 = m * q := by
  have hq2 : q ≠ 2 := by omega
  have htwo : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact (hp2 h).elim
    · omega
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
  exact ⟨2*k, by omega, by simp, by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hk⟩

theorem successor_eq_residue {q p m : ℕ} (he : p + 1 = m * q) :
    successor (q % modulus) m = p % modulus := by
  unfold successor
  rw [← Nat.mod_add_mod (m * (q % modulus)) modulus (modulus - 1), Nat.mul_mod_mod,
    Nat.mod_add_mod, ← he]
  have hadd : p + 1 + (modulus - 1) = p + modulus := by
    rw [Nat.add_assoc]; rfl
  rw [hadd, Nat.add_mod_right]

theorem weight_step_of_rows (rows : RowsValid) {q p : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * weight p ≤ weight q := by
  obtain ⟨m, hm, hEven, he⟩ := even_quotient hq hq5 hp hp2 hd
  have hmrat : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have heRat : (p : ℚ) + 1 = (m : ℚ) * (q : ℚ) := by exact_mod_cast he
  apply coefficientWeight_step (m := (m : ℚ)) (by exact_mod_cast hq.two_le)
    (by exact_mod_cast hp.two_le) (coefficient_bounds rows q).2
    (coefficient_bounds rows p).2 heRat
  cases hu : unit (q % modulus) with
  | false =>
    rw [show coefficient q = 1 by simp [coefficient, hu], mul_one]
    linarith only [(coefficient_bounds rows p).2, hmrat]
  | true =>
    have hq7 := unit_prime_at_least_seven hq hq5 hu
    have hm2q : 2 * q ≤ m * q := Nat.mul_le_mul_right q hm
    have hp13 : 13 ≤ p := by omega
    have hpU := unit_of_prime_large hp hp13
    rw [show coefficient q = alphaAt (q % modulus) by simp [coefficient, hu],
      show coefficient p = alphaAt (p % modulus) by simp [coefficient, hpU]]
    by_cases hsmall : m < cutoff
    · have hs := successor_eq_residue he
      have hedge := checked_finite_edge rows (residue_lt q) hu hm hEven hsmall (hs ▸ hpU)
      simpa only [hs] using hedge
    · apply coefficient_tail_guard (k := 16) (by decide)
      · have hlarge : 16 ≤ m := Nat.le_of_not_gt hsmall
        exact_mod_cast hlarge
      · exact (alphaAt_bounds rows (residue_lt q) hu).1
      · exact (alphaAt_bounds rows (residue_lt p) hpU).2

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
  weight_bounds_of_rows row_checked hq

theorem weight_step {q p : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * weight p ≤ weight q :=
  weight_step_of_rows row_checked hq hq5 hp hp2 hd

end SevenResidueTableSound

#print axioms SevenResidueTableSound.weight_bounds
#print axioms SevenResidueTableSound.weight_step
