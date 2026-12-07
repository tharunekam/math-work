import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RamseyEditBarrier

/-- Number of binary words within the indicated Hamming radius. -/
def ball (m h : ℕ) : ℕ := ∑ j ∈ Finset.range (h+1), m.choose j

/-- The integer weighted binomial bound used for both edit radii. -/
theorem weighted_ball (m h u : ℕ) (hm : h ≤ m) (hu : 0 < u) :
    u ^ (m-h) * ball m h ≤ (1+u)^m := by
  unfold ball
  rw [Finset.mul_sum]
  calc
    (∑ j ∈ Finset.range (h+1), u^(m-h)*m.choose j) ≤
        ∑ j ∈ Finset.range (h+1), u^(m-j)*m.choose j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu (by omega))
    _ ≤ ∑ j ∈ Finset.range (m+1), u^(m-j)*m.choose j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hm))
    _ = (1+u)^m := by simpa using (add_pow (1 : ℕ) u m).symm

/-- Integer form of the one-third radius entropy bound. -/
theorem third_ball (m : ℕ) : (ball m (m/3))^192 ≤ 2^(177*m) := by
  have w := Nat.pow_le_pow_left (weighted_ball m (m/3) 2 (Nat.div_le_self ..) (by decide)) 192
  have shift : (2 : ℕ)^(128*m) ≤ (2^(m-m/3))^192 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : (2 : ℕ)^(128*m)*(ball m (m/3))^192 ≤ 2^(128*m)*2^(177*m) := by
    calc
      _ ≤ (2^(m-m/3))^192*(ball m (m/3))^192 := Nat.mul_le_mul_right _ shift
      _ = (2^(m-m/3)*ball m (m/3))^192 := (mul_pow ..).symm
      _ ≤ ((1+2)^m)^192 := w
      _ = ((3 : ℕ)^192)^m := by rw [← pow_mul,← pow_mul,Nat.mul_comm m 192]
      _ ≤ ((2 : ℕ)^305)^m :=
        Nat.pow_le_pow_left (by decide +kernel : (3 : ℕ)^192 ≤ 2^305) m
      _ = 2^(128*m)*2^(177*m) := by rw [← pow_mul,← pow_add]; congr 1 <;> omega
  exact Nat.le_of_mul_le_mul_left h (pow_pos (by decide) _)

/-- Integer form of the one-quarter radius entropy bound. -/
theorem quarter_ball (m : ℕ) : (ball m (m/4))^16 ≤ 2^(13*m) := by
  have w := Nat.pow_le_pow_left (weighted_ball m (m/4) 3 (Nat.div_le_self ..) (by decide)) 16
  have shift : (2 : ℕ)^(19*m) ≤ (3^(m-m/4))^16 := by
    calc
      _ = ((2 : ℕ)^19)^m := pow_mul ..
      _ ≤ ((3 : ℕ)^12)^m := Nat.pow_le_pow_left (by decide +kernel : (2 : ℕ)^19 ≤ 3^12) m
      _ = 3^(12*m) := (pow_mul ..).symm
      _ ≤ 3^((m-m/4)*16) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_mul ..
  have h : (2 : ℕ)^(19*m)*(ball m (m/4))^16 ≤ 2^(19*m)*2^(13*m) := by
    calc
      _ ≤ (3^(m-m/4))^16*(ball m (m/4))^16 := Nat.mul_le_mul_right _ shift
      _ = (3^(m-m/4)*ball m (m/4))^16 := (mul_pow ..).symm
      _ ≤ ((1+3)^m)^16 := w
      _ = (2 : ℕ)^(19*m)*2^(13*m) := by
        change (((2 : ℕ)^2)^m)^16 = _
        rw [← pow_mul,← pow_mul,← pow_add]
        congr 1 <;> omega
  exact Nat.le_of_mul_le_mul_left h (pow_pos (by decide) _)

/-- Counting all supports and their one-third-radius Hamming balls leaves
at most a 2^(1-m/64) fraction, written without division or real powers. -/
theorem third_support_budget (m profiles : ℕ) (h : profiles ≤ 2^((m+15)/16)) :
    (profiles * ball m (m/3))^192 ≤ 2^(189*m+192) := by
  rw [mul_pow]
  calc
    _ ≤ (2^((m+15)/16))^192 * 2^(177*m) := Nat.mul_le_mul (Nat.pow_le_pow_left h _) (third_ball m)
    _ = 2^(((m+15)/16)*192+177*m) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The analogous union bound gives a 2^(1-m/48) fraction at radius m/4. -/
theorem quarter_support_budget (m profiles : ℕ) (h : profiles ≤ 2^((m+5)/6)) :
    (profiles * ball m (m/4))^48 ≤ 2^(47*m+48) := by
  have raised := Nat.pow_le_pow_left (quarter_ball m) 3
  have side : (ball m (m/4))^48 ≤ 2^(39*m) := by
    calc
      _ = ((ball m (m/4))^16)^3 := pow_mul ..
      _ ≤ ((2 : ℕ)^(13*m))^3 := raised
      _ = 2^(39*m) := by rw [← pow_mul]; congr 1 <;> omega
  rw [mul_pow]
  calc
    _ ≤ (2^((m+5)/6))^48 * 2^(39*m) := Nat.mul_le_mul (Nat.pow_le_pow_left h _) side
    _ = 2^(((m+5)/6)*48+39*m) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end RamseyEditBarrier

#print axioms RamseyEditBarrier.weighted_ball
#print axioms RamseyEditBarrier.third_ball
#print axioms RamseyEditBarrier.quarter_ball
#print axioms RamseyEditBarrier.third_support_budget
#print axioms RamseyEditBarrier.quarter_support_budget
