import Mathlib.Tactic

namespace E138Regularity.GowersIndicatorTransfer

private theorem k_bounded_by_power (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have pos : 0 < 2^k := by positivity
    omega

/-- Integer dyadic majorant of the exact denominator 256 k² 2^k, with no real logarithms. -/
theorem original_r1_dyadic_denominator (k : ℕ) :
    256 * k^2 * 2^k ≤ 2^(8+3*k) := by
  have bound := Nat.pow_le_pow_left (k_bounded_by_power k) 2
  calc
    _ ≤ 256 * (2^k)^2 * 2^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
    _ = 2^8 * (2^(k*2)*2^k) := by rw [pow_mul]; ring
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega

private theorem r1_linear_growth {k : ℕ} (hk : 4 ≤ k) : 8+3*k ≤ 2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have room : 8 + 3*(k+1) ≤ 2*(8+3*k) := by omega
    omega

/-- Quantitative room for both the sqrt(η) beta lower bound and the empirical-mean loss,
at every literal R1 parameter k≥4. The proof computes only natural exponents. -/
theorem original_r1_indicator_exponent_room {k : ℕ} (hk : 4 ≤ k) :
    6 + 2*(k-1) + 3*2^(k-1)*(8+3*k) ≤ 2^(2^(k+7)-1) := by
  have lin := r1_linear_growth hk
  have small : 6 + 2*(k-1) ≤ 2^(2*k) := calc
    _ ≤ 8+3*k := by omega
    _ ≤ 2^(k+1) := lin
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have product : 2^(k-1)*(8+3*k) ≤ 2^(2*k) := calc
    _ ≤ 2^(k-1)*2^(k+1) := Nat.mul_le_mul_left _ lin
    _ = _ := by rw [← pow_add]; congr 1; omega
  have base : 2*k+2 ≤ 2^(k+7)-1 := by
    have mono : 2^(k+1) ≤ 2^(k+7) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  calc
    _ ≤ 4*2^(2*k) := by nlinarith only [small, product]
    _ = 2^(2*k+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) base

/-- The square of the actual dyadic beta still dominates the literal η. -/
theorem original_r1_beta_square_reserve {B a : ℕ} (pos : 0 < B) (room : a ≤ 2^(B-1)) :
    2*(a * 2^(2*B)) ≤ 2^(3*B) := by
  have two : 2*2^(B-1) = 2^B := calc
    _ = 2^((B-1)+1) := by rw [pow_succ,Nat.mul_comm]
    _ = _ := by congr 1; omega
  calc
    _ = (2*a)*2^(2*B) := by ring
    _ ≤ (2*2^(B-1))*2^(2*B) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)
    _ = _ := by rw [two,← pow_add]; congr 1; omega

end E138Regularity.GowersIndicatorTransfer
