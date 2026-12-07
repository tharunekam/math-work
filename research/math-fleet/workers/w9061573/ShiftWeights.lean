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

namespace Erdos25ShiftWeights
open Finset

/-- Averaging translated windows turns a uniform full-period mass into a discrepancy bound.
It applies to every starting point, including values before the first period. -/
theorem periodic_window_upper (w : ℕ → ℝ) (anti : Antitone w) (w0 : ∀ k, 0 ≤ w k)
    (f : ℤ → ℝ) (f0 : ∀ z, 0 ≤ f z) (f1 : ∀ z, f z ≤ 1)
    (T n : ℕ) (hT : 0 < T) (a : ℤ) (density : ℝ)
    (cycle : ∀ z : ℤ, ∑ b ∈ range T, f (z+b) = (T:ℝ)*density) :
    window w f a n ≤ density*(∑ k ∈ range n, w k) + ∑ k ∈ range (min T n), w k := by
  let cost := ∑ k ∈ range (min T n), w k
  have each (b : ℕ) (hb : b ∈ range T) :
      window w f a n ≤ window w f (a+b) n + cost := by
    have sub : range (min b n) ⊆ range (min T n) :=
      range_mono (min_le_min (le_of_lt (mem_range.mp hb)) (le_refl _))
    have err : (∑ k ∈ range (min b n), w k) ≤ cost :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => w0 i)
    linarith [window_forward w anti w0 f f0 f1 a n b]
  have avg : (∑ b ∈ range T, window w f (a+b) n) = (T:ℝ)*(density*(∑ k ∈ range n, w k)) := by
    simp only [window]
    rw [sum_comm]
    calc
      _ = ∑ k ∈ range n, w k * (∑ b ∈ range T, f ((a+k)+b)) := by
        apply sum_congr rfl
        intro k _
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        rw [show a + (b:ℤ) + k = a + k + b by omega]
      _ = _ := by
        simp only [cycle, ← sum_mul]
        ring
  have hsum := sum_le_sum each
  rw [sum_add_distrib,avg] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have ht : (0:ℝ)<T := by exact_mod_cast hT
  apply (mul_le_mul_iff_right₀ ht).mp
  dsimp [cost] at *
  linarith only [hsum]

/-- A cumulative nonnegative hazard can charge at most h before it first exceeds h. -/
theorem stopped_budget (weights : ℕ → ℝ) (pos : ∀ i, 0 ≤ weights i)
    (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    (∑ i ∈ range n, if (∑ j ∈ range (i+1), weights j) ≤ h then weights i else 0) ≤ h := by
  let guarded := fun i => if (∑ j ∈ range (i+1), weights j) ≤ h then weights i else 0
  have small (i : ℕ) : guarded i ≤ weights i := by
    dsimp [guarded]
    split_ifs
    · exact le_refl _
    · exact pos _
  change (∑ i ∈ range n, guarded i) ≤ h
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    by_cases safe : (∑ j ∈ range (n+1), weights j) ≤ h
    · exact (sum_le_sum fun i _ => small i).trans safe
    · rw [sum_range_succ]
      simpa [guarded, safe] using ih

#print axioms periodic_window_upper
#print axioms stopped_budget
end Erdos25ShiftWeights

namespace Erdos25ShiftWeights

open Finset

/-- Harmonic interval sums change by at most b/(Y+1) under a translation
of b integers, uniformly in the bounded function and its starting point. -/
theorem dyadic_harmonic_translate (f : ℤ → ℝ)
    (f0 : ∀ t, 0 ≤ f t) (f1 : ∀ t, f t ≤ 1) (a : ℤ) (Y b : ℕ) :
    let w : ℕ → ℝ := fun k => 1 / ((Y:ℝ) + k + 1)
    |window w f (a+b) Y - window w f a Y| ≤ (b:ℝ) / ((Y:ℝ)+1) := by
  dsimp only
  let w : ℕ → ℝ := fun k => 1 / ((Y:ℝ) + k + 1)
  have nonneg (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have anti : Antitone w := by
    intro j k hjk
    apply one_div_le_one_div_of_le (by positivity)
    have ord : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hjk
    linarith
  calc
    |window w f (a+b) Y - window w f a Y| ≤ ∑ k ∈ range (min b Y), w k :=
      window_translate w anti nonneg f f0 f1 a Y b
    _ ≤ ∑ _k ∈ range (min b Y), w 0 := by
      apply sum_le_sum
      intro k _
      exact anti (Nat.zero_le k)
    _ = ((min b Y : ℕ):ℝ)/((Y:ℝ)+1) := by simp [w, div_eq_mul_inv]
    _ ≤ (b:ℝ)/((Y:ℝ)+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast min_le_left b Y

end Erdos25ShiftWeights

#print axioms Erdos25ShiftWeights.dyadic_harmonic_translate
