import Mathlib

namespace MO364725.Resume.DualTransferCut

-- These scalar lemmas assume the lattice/matroid identities separately.
theorem dual_failed_cut (n r m l b c : ℕ)
    (hpart : m + l = n) (hb : r ≤ l + b) (hc : r ≤ m + c)
    (h : b + c < r) :
    (l + b - r) + (m + c - r) < n - r := by
  omega

theorem dual_defect_identity (l u b r : ℕ)
    (hbu : b ≤ u) (hb : r ≤ l + b) :
    (l + u - r) - (l + b - r) = u - b := by
  omega

theorem overlap_le_corank (u v r m l : ℕ)
    (hu : u ≤ m) (hv : v ≤ l) :
    u + v - r ≤ m + l - r := by
  omega

theorem overlap_le_rank (u v r : ℕ) (hu : u ≤ r) (hv : v ≤ r) :
    u + v - r ≤ r := by
  omega

theorem both_defects_large (w d e k j : ℕ)
    (hd : d + k ≤ w) (he : e + j ≤ w) (h : w < d + e) :
    j < d ∧ k < e := by
  omega

theorem joint_divisor_bound (a b x y : ℕ) (h : a * b ∣ x)
    (hx : 0 < x) (hy : x ^ 2 ≤ y) :
    (a * b) ^ 2 ≤ y := by
  have hl : a * b ≤ x := Nat.le_of_dvd hx h
  nlinarith [Nat.mul_le_mul hl hl]

theorem binary_ternary_first_overlap (w d e : ℕ)
    (hw : 7 ≤ w) (hs : w ≤ 9) (hd : d + 3 ≤ w)
    (he : e + 3 ≤ w) (hf : w < d + e)
    (hb : 8 ≤ w → d + 4 ≤ w) :
    (w - 1) ^ (w - 1) < (2 ^ d * 3 ^ e) ^ 2 := by
  have hd' : d ≤ 9 := by omega
  have he' : e ≤ 9 := by omega
  interval_cases w <;> interval_cases d <;> interval_cases e <;>
    norm_num at * <;> omega

set_option maxHeartbeats 0 in
theorem five_seven_scalar (w : ℕ) (h : 9 ≤ w) (hw : w ≤ 34) :
    (w - 1) ^ (w - 1) < (5 ^ (w - 4) * 7 ^ 5) ^ 2 := by
  interval_cases w <;> norm_num

set_option maxHeartbeats 0 in
theorem seven_eleven_scalar (w : ℕ) (h : 9 ≤ w) (hw : w ≤ 61) :
    (w - 1) ^ (w - 1) < (7 ^ (w - 4) * 11 ^ 5) ^ 2 := by
  interval_cases w <;> norm_num

theorem high_prime_cut_total (w d e : ℕ)
    (hd : d + 4 ≤ w) (he : e + 4 ≤ w) (hf : w < d + e) :
    9 ≤ w ∧ 5 ≤ d ∧ 5 ≤ e ∧ w - 4 ≤ d + (e - 5) := by
  omega

end MO364725.Resume.DualTransferCut
