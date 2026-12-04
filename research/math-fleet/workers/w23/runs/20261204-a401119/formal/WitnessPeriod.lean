import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OddDescent
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem pow_from_witness_period {K : Type*} [Monoid K] {L d r j : ℕ}
    (x : K) (hL : x ^ L = 1) (h : Nat.ModEq L d (r * 2 ^ j)) :
    x ^ d = (x ^ r) ^ (2 ^ j) := by
  exact (pow_eq_pow_of_modEq x hL h).trans (pow_mul x r (2 ^ j))

theorem odd_witness_period_exclusion {n t e m L d r j : ℕ} (ht : t ≠ 0)
    (hn : n ≠ 0) (htn : t ∣ n) (hdegree : e * m = t) (hm : Odd m)
    (x b : GaloisField 2 t) (hxL : x ^ L = 1) (hx1L : (x + 1) ^ L = 1)
    (hb : b ^ (2 ^ e) = b) (hder : (x + 1) ^ r + x ^ r = b)
    (hout : x ^ (2 ^ e) ≠ x) (h : Nat.ModEq L d (r * 2 ^ j)) :
    4 < diffUnif n d := by
  apply lt_of_lt_of_le _ (diffUnif_subfield_le ht hn htn d)
  apply diffUnif_gt_four_of_odd_descent_witness ht hdegree hm (b ^ (2 ^ j)) x
  · rw [← pow_mul, Nat.mul_comm (2 ^ j) (2 ^ e), pow_mul, hb]
  · rw [pow_from_witness_period (x + 1) hx1L h, pow_from_witness_period x hxL h,
      ← hder, add_pow_char_pow]
  · exact hout

theorem finite_set_witness_period_exclusion {n t L d r j w : ℕ} (ht : t ≠ 0)
    (hn : n ≠ 0) (htn : t ∣ n) (S : Set (GaloisField 2 t)) (b : GaloisField 2 t)
    (hsize : w ≤ S.ncard) (hperiod : ∀ x ∈ S, x ^ L = 1 ∧ (x + 1) ^ L = 1)
    (hder : ∀ x ∈ S, (x + 1) ^ r + x ^ r = b)
    (h : Nat.ModEq L d (r * 2 ^ j)) : w ≤ diffUnif n d := by
  have hsub : S ⊆ differenceFiber d 1 (b ^ (2 ^ j)) := by
    intro x hx
    change (x + 1) ^ d + x ^ d = b ^ (2 ^ j)
    rw [pow_from_witness_period (x + 1) (hperiod x hx).2 h,
        pow_from_witness_period x (hperiod x hx).1 h, ← hder x hx, add_pow_char_pow]
  exact ((hsize.trans (Set.ncard_le_ncard hsub)).trans
    (ncard_differenceFiber_le_diffUnif t d 1 (b ^ (2 ^ j)) one_ne_zero)).trans
      (diffUnif_subfield_le ht hn htn d)

end MathFleet.W23.A401119
