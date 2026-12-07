import Mathlib

namespace DifferenceDensityBudget

open Finset
open scoped BigOperators

/-- Summing the pointwise tangent inequality for the square function. -/
private theorem linear_bound (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :
    2*t*(∑ i ∈ s, f i) ≤ (∑ i ∈ s, (f i)^2) + s.card*t^2 := by
  have h := Finset.sum_le_sum (s := s) (f := fun i => (2*t)*f i)
    (g := fun i => (f i)^2 + t^2) (fun i _ => by nlinarith [sq_nonneg (f i-t)])
  simpa [Finset.mul_sum, Finset.sum_add_distrib, nsmul_eq_mul] using h

/-- A normalized cumulative count at fourfold scales, written in terms of
the contribution of the most recent shell divided by the square root of scale. -/
noncomputable def cumulative (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | r+1 => cumulative w r / 2 + w (r+1)

private theorem cumulative_sum (w : ℕ → ℝ) (R : ℕ) :
    (∑ r ∈ Finset.range (R+1), cumulative w r) + cumulative w R =
      2*(∑ r ∈ Finset.range (R+1), w r) := by
  induction R with
  | zero => simp [cumulative]; ring
  | succ R ih =>
    rw [Finset.sum_range_succ _ (R+1), Finset.sum_range_succ _ (R+1), cumulative]
    linarith

/-- A lower bound at every fourfold scale costs energy linearly in the
number of scales, even when individual shells have no lower bound. -/
theorem multiscale_energy (w : ℕ → ℝ) (R : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ r ≤ R, L ≤ cumulative w r) :
    ((R:ℝ)+1)*L^2 ≤ 4*(∑ r ∈ Finset.range (R+1), (w r)^2) := by
  have hsum := Finset.sum_le_sum (s := Finset.range (R+1))
    (f := fun _ => L) (g := cumulative w)
    (fun i hi => hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hl : ((R:ℝ)+1)*L ≤ ∑ r ∈ Finset.range (R+1), cumulative w r := by
    simpa [nsmul_eq_mul] using hsum
  have hw : ((R:ℝ)+1)*L ≤ 2 * ∑ r ∈ Finset.range (R+1), w r := by
    linarith [cumulative_sum w R, hc R (le_refl R)]
  have ht := linear_bound (Finset.range (R+1)) w (L/2)
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at ht
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hw)]

/-- The shell ending at block 4^r has at most 4^r equal-width blocks.
Its squared normalized mass is bounded by the sum of squared block counts. -/
theorem shell_square (s : Finset ℕ) (f : ℕ → ℝ) (r : ℕ) (hs : s.card ≤ 4^r) :
    ((∑ i ∈ s, f i)/(2:ℝ)^r)^2 ≤ ∑ i ∈ s, (f i)^2 := by
  let z : ℝ := ∑ i ∈ s, f i
  let t := z / (4:ℝ)^r
  have hc : (s.card:ℝ) ≤ (4:ℝ)^r := by exact_mod_cast hs
  have h := linear_bound s f t
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  change 2*t*z ≤ _ at h
  have h4 : (4:ℝ)^r ≠ 0 := by positivity
  have h2 : ((2:ℝ)^r)^2 = (4:ℝ)^r := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [div_pow, h2, div_le_iff₀ (by positivity)]
  change z^2 ≤ _
  dsimp [t] at h hmul
  field_simp [h4] at h hmul
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 4^r)).mp
  nlinarith only [h, hmul]

/-- All shell energies come from the same finite set of positive differences.
Here B is the number of marks counted and D the number of distinct differences
available to all of the equal-width blocks. -/
theorem difference_budget (windows : ℕ → Finset ℕ) (count : ℕ → ℝ)
    (R : ℕ) (L B D : ℝ) (hL : 0 ≤ L)
    (size : ∀ r ≤ R, (windows r).card ≤ 4^r)
    (mass : ∀ r ≤ R, L ≤ cumulative (fun j =>
      (∑ i ∈ windows j, count i)/(2:ℝ)^j) r)
    (pairs : (∑ r ∈ Finset.range (R+1), ∑ i ∈ windows r, (count i)^2) ≤ B + 2*D) :
    (((R:ℝ)+1)*L^2 - 4*B)/8 ≤ D := by
  let w : ℕ → ℝ := fun j => (∑ i ∈ windows j, count i)/(2:ℝ)^j
  have he := multiscale_energy w R L hL mass
  have hsum : (∑ r ∈ Finset.range (R+1), (w r)^2) ≤
      ∑ r ∈ Finset.range (R+1), ∑ i ∈ windows r, (count i)^2 := by
    apply Finset.sum_le_sum
    intro r hr
    exact shell_square _ _ _ (size r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
  linarith

end DifferenceDensityBudget
