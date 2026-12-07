import Mathlib

noncomputable section
open scoped BigOperators

namespace WastlundQueueHarmonicEnergy

/-- tail k r = 1/(r+1) + ... + 1/k for r<k. -/
def tail : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, r => if r < k+1 then tail k r+1/((k:ℝ)+1) else 0

theorem outside {k r : ℕ} (h : k ≤ r) : tail k r=0 := by
  cases k with
  | zero => rfl
  | succ k => simp only [tail,if_neg (by omega : ¬r < k+1)]

theorem nonneg (k r : ℕ) : 0 ≤ tail k r := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    simp only [tail]
    split_ifs <;> positivity

theorem sum_tail (k : ℕ) :
    (∑ r ∈ Finset.range k, tail k r)=(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
        tail (k+1) r=tail k r+1/((k:ℝ)+1) := if_pos (Finset.mem_range.mp hr)
    simp_rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, outside (le_rfl : k ≤ k),add_zero,ih]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp

/-- The square sum increases by precisely two minus the new reciprocal. -/
theorem square_step (k : ℕ) :
    (∑ r ∈ Finset.range (k+1), (tail (k+1) r)^2) =
      (∑ r ∈ Finset.range k, (tail k r)^2)+2-1/((k:ℝ)+1) := by
  let a : ℝ := 1/((k:ℝ)+1)
  have ha : ((k:ℝ)+1)*a=1 := by dsimp [a]; field_simp
  have entry (r : ℕ) (hr : r ∈ Finset.range (k+1)) :
      (tail (k+1) r)^2=(tail k r)^2+(2*a)*(tail k r)+a^2 := by
    simp only [tail,if_pos (Finset.mem_range.mp hr)]
    dsimp [a]
    ring
  rw [Finset.sum_congr rfl entry,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_range_succ (fun r => (tail k r)^2),
    Finset.sum_range_succ (fun r => tail k r),outside (le_rfl : k ≤ k),sum_tail]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    zero_pow (by decide : 2 ≠ 0),add_zero]
  change _ = _ + 2 - a
  linear_combination (a+2)*ha

theorem square_sum_le (k : ℕ) :
    (∑ r ∈ Finset.range k, (tail k r)^2) ≤ 2*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [square_step,Nat.cast_add,Nat.cast_one]
    have h : 0 ≤ 1/((k:ℝ)+1) := by positivity
    linarith

end WastlundQueueHarmonicEnergy
