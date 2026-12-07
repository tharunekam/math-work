import Mathlib

namespace Erdos25ShiftWeights

open Finset

/-- A weighted interval starting at an arbitrary integer, including negative starts. -/
def window (w : ℕ → ℝ) (f : ℤ → ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, w k * f (a+k)

/-- Moving a decreasing nonnegative weight to the right can cost at most
the mass of its leading b positions, uniformly in the indicator. -/
theorem window_forward (w : ℕ → ℝ) (anti : Antitone w) (w0 : ∀ k, 0 ≤ w k)
    (f : ℤ → ℝ) (f0 : ∀ j, 0 ≤ f j) (f1 : ∀ j, f j ≤ 1)
    (a : ℤ) (n b : ℕ) :
    window w f a n ≤ window w f (a+b) n + ∑ k ∈ range (min b n), w k := by
  have head (m : ℕ) : window w f a m ≤ ∑ k ∈ range m, w k := by
    apply sum_le_sum
    intro k _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (f1 (a+k)) (w0 k)
  have nonneg (z : ℤ) (m : ℕ) : 0 ≤ window w f z m := by
    apply sum_nonneg
    intro k _
    exact mul_nonneg (w0 k) (f0 _)
  by_cases hb : b ≤ n
  · rw [min_eq_left hb]
    have he : b+(n-b) = n := by omega
    have split := sum_range_add (fun k => w k*f (a+(k:ℤ))) b (n-b)
    rw [he] at split
    have tail :
        (∑ k ∈ range (n-b), w (b+k)*f (a+((b+k:ℕ):ℤ))) ≤
          window w f (a+b) (n-b) := by
      apply sum_le_sum
      intro k _
      simp only [Nat.cast_add, ← add_assoc]
      exact mul_le_mul_of_nonneg_right (anti (by omega : k ≤ b+k)) (f0 _)
    have extend : window w f (a+b) (n-b) ≤ window w f (a+b) n := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n b))
      intro k _ _
      exact mul_nonneg (w0 k) (f0 _)
    change window w f a n = window w f a b + _ at split
    linarith [head b, tail.trans extend]
  · rw [min_eq_right (by omega : n ≤ b)]
    linarith [head n, nonneg (a+b) n]

/-- Complementing the bounded function gives the full signed comparison
with the same constant. Equality is possible for an interval indicator. -/
theorem window_translate (w : ℕ → ℝ) (anti : Antitone w) (w0 : ∀ k, 0 ≤ w k)
    (f : ℤ → ℝ) (f0 : ∀ j, 0 ≤ f j) (f1 : ∀ j, f j ≤ 1)
    (a : ℤ) (n b : ℕ) :
    |window w f (a+b) n - window w f a n| ≤ ∑ k ∈ range (min b n), w k := by
  have h := window_forward w anti w0 f f0 f1 a n b
  have comp := window_forward w anti w0 (fun z => 1-f z)
    (fun z => sub_nonneg.mpr (f1 z)) (fun z => by linarith [f0 z]) a n b
  have total (u : ℤ) : window w (fun z => 1-f z) u n =
      (∑ k ∈ range n, w k) - window w f u n := by
    simp only [window, mul_sub, mul_one, sum_sub_distrib]
  rw [total,total] at comp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos25ShiftWeights
