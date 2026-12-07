import Mathlib

namespace McCranieAudit

-- Algebraic core only; this file does not assert the original conjecture.
theorem defect_identity (k u v : ℤ) :
    let w := u - 1
    let T := v * w + u ^ 2 + u + 1
    let D := v ^ 2 - k * T
    let d := (k + 1) * w - v
    let j := w - ((k + 2) * d + 3 * k)
    D = (j * (d + 3) - 3) * k + (d + j) ^ 2 := by
  dsimp
  ring

theorem excess_positive (k d w D : ℤ)
    (hk : 3 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ k) (hw : 1 ≤ w)
    (hD : 0 < D)
    (heq : D = w ^ 2 - ((k + 2) * d + 3 * k) * w + d ^ 2 - 3 * k)
    (hne : w ≠ (k + 2) * d + 3 * k) :
    (k + 2) * d + 3 * k < w := by
  by_contra! h
  have hw' : w ≤ (k + 2) * d + 3 * k - 1 := by omega
  have hprod := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw')
  have hdkprod := mul_nonneg (show 0 ≤ d by omega) (sub_nonneg.mpr hdk)
  nlinarith

theorem defect_lower_bound (k d j : ℤ)
    (hk : 3 ≤ k) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    k + 4 ≤ (j * (d + 3) - 3) * k + (d + j) ^ 2 := by
  have ha : 1 ≤ j * (d + 3) - 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ d + 3 by omega)]
  have hb : 4 ≤ (d + j) ^ 2 := by
    nlinarith [sq_nonneg (d + j - 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ k by omega)]

theorem next_gap (k d j : ℤ)
    (hk : 3 ≤ k) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hod : Odd d) (hoj : Odd j) (hne : d ≠ 1 ∨ j ≠ 1) :
    3 * k + 16 ≤ (j * (d + 3) - 3) * k + (d + j) ^ 2 := by
  rcases hod with ⟨a, ha⟩
  rcases hoj with ⟨b, hb⟩
  have hchoice : 3 ≤ d ∨ 3 ≤ j := by omega
  have hsum : 4 ≤ d + j := by omega
  have halpha : 3 ≤ j * (d + 3) - 3 := by
    rcases hchoice with hd3 | hj3
    · nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ d + 3 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ j - 3 by omega) (show 0 ≤ d + 3 by omega)]
  have hsq : 16 ≤ (d + j) ^ 2 := by
    nlinarith [sq_nonneg (d + j - 4)]
  nlinarith [mul_nonneg (show 0 ≤ j * (d + 3) - 3 - 3 by omega)
    (show 0 ≤ k by omega)]

theorem special_prime : Nat.Prime 4327 := by norm_num

theorem special_nonsquare (s : ℤ) : s ^ 2 ≠ 4325 := by
  intro hs
  have hlo : -65 ≤ s := by
    by_contra! h
    nlinarith [sq_nonneg (s + 66)]
  have hhi : s ≤ 65 := by
    by_contra! h
    nlinarith [sq_nonneg (s - 66)]
  nlinarith [mul_nonneg (show 0 ≤ 65 - s by omega) (show 0 ≤ 65 + s by omega)]

theorem cofactor_identity (k M S E A : ℤ)
    (h : k * S * (A + E) = (k + 1) * M * E + k - 1) :
    ((k + 1) * M - k * S) * E = k * S * A - (k - 1) := by
  linear_combination -h

theorem euler_rearrangement (k M S q E A : ℤ)
    (hsum : (q - 1) * A = E - 1)
    (h : k * S * (A + E) = (k + 1) * M * E + k - 1) :
    E * ((k + 1) * M - q * ((k + 1) * M - k * S)) =
      k * S + (k - 1) * (q - 1) := by
  linear_combination (q - 1) * h - k * S * hsum

theorem euler_prime_ratio (k M S q D E : ℤ)
    (hk : 3 ≤ k) (hS : 0 < S) (hq : 1 ≤ q) (hE : 0 < E)
    (hD : 3 * k + 16 ≤ D)
    (h : E * ((k + 1) * M - q * D) = k * S + (k - 1) * (q - 1)) :
    3 * q < M := by
  have hr : 0 < k * S + (k - 1) * (q - 1) := by
    nlinarith [mul_pos (show 0 < k by omega) hS,
      mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ q - 1 by omega)]
  have hb : 0 < (k + 1) * M - q * D := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hE) hn
    linarith
  have hmul := mul_nonneg (show 0 ≤ q by omega)
    (show 0 ≤ D - (3 * k + 16) by omega)
  by_contra! hn
  have hz := mul_nonneg (show 0 ≤ k + 1 by omega) (show 0 ≤ 3 * q - M by omega)
  nlinarith

#print axioms cofactor_identity
#print axioms euler_rearrangement
#print axioms euler_prime_ratio
#print axioms defect_identity
#print axioms excess_positive
#print axioms defect_lower_bound
#print axioms next_gap
#print axioms special_prime
#print axioms special_nonsquare

end McCranieAudit
