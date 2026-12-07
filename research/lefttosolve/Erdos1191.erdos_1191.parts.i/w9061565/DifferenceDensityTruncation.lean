import DifferenceDensityProfile

namespace DifferenceDensityTruncation

open Finset
open scoped BigOperators
open DifferenceDensityBudget (cumulative)

/-- Starting at the first retained shell removes precisely the geometrically
decaying contribution from the old prefix. -/
theorem truncate_cumulative (w : ℕ → ℝ) (s n : ℕ) :
    cumulative (fun j => w (s+j+1)) n =
      cumulative w (s+n+1) - (1/2:ℝ)^(n+1)*cumulative w s := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, zero_add, pow_one, cumulative]
    ring
  | succ n ih =>
    have hi : s+(n+1)+1 = (s+n+1)+1 := by omega
    rw [hi, cumulative, cumulative, ih, pow_succ (1/2:ℝ) (n+1)]
    ring_nf

private theorem half_sum (n : ℕ) :
    (∑ r ∈ range n, (1/2:ℝ)^(r+1)) + (1/2:ℝ)^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : (1/2:ℝ)^(n+1) = (1/2:ℝ)^n/2 := by rw [pow_succ]; ring
    linarith

/-- The cumulative loss across all retained shells is bounded by one copy
of the old normalized count times the largest target value. -/
theorem prefix_error (h : ℕ → ℝ) (H I : ℝ) (R : ℕ) (hH : 0 ≤ H) (hI : 0 ≤ I)
    (hh : ∀ r ≤ R, h r ≤ H) :
    (∑ r ∈ range (R+1), h r*((1/2:ℝ)^(r+1)*I)) ≤ H*I := by
  have he := sum_le_sum (s := range (R+1))
    (f := fun r => h r*((1/2:ℝ)^(r+1)*I)) (g := fun r => (1/2:ℝ)^(r+1)*(H*I))
    (fun r hr => by
      have hh' := mul_le_mul_of_nonneg_right (hh r (Nat.le_of_lt_succ (mem_range.mp hr)))
        (mul_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(r+1)) hI)
      linarith only [hh'])
  rw [← sum_mul] at he
  have hb : (∑ r ∈ range (R+1), (1/2:ℝ)^(r+1)) ≤ 1 := by
    linarith [half_sum (R+1), show 0 ≤ (1/2:ℝ)^(R+1) by positivity]
  exact he.trans (by simpa using mul_le_mul_of_nonneg_right hb (mul_nonneg hH hI))

/-- A finite difference budget localized strictly after shell s. This version
charges a single prefix term and uses every subsequent shell through s+R+1. -/
theorem truncated_budget (w h energy : ℕ → ℝ) (s R : ℕ) (H B D : ℝ)
    (hH : 0 ≤ H) (hI : 0 ≤ cumulative w s)
    (hpos : ∀ r ≤ R, 0 ≤ h r) (hcap : ∀ r ≤ R, h r ≤ H)
    (mass : ∀ r ≤ R, h r ≤ cumulative w (s+r+1))
    (shell : ∀ r ≤ R, 4*(w (s+r+1))^2 ≤ 3*energy r)
    (pairs : (∑ r ∈ range (R+1), energy r) ≤ B+2*D) :
    ((∑ r ∈ range (R+1), (h r)^2) - 2*H*cumulative w s - 3*B)/6 ≤ D := by
  have hm : ∀ r ≤ R, h r-(1/2:ℝ)^(r+1)*cumulative w s ≤
      cumulative (fun j => w (s+j+1)) r := by
    intro r hr
    rw [truncate_cumulative]
    exact sub_le_sub_right (mass r hr) _
  have hb := DifferenceDensityProfile.localized_difference_budget
    (fun j => w (s+j+1)) h (fun r => (1/2:ℝ)^(r+1)*cumulative w s) energy
    R B D hpos hm shell pairs
  linarith [prefix_error h H (cumulative w s) R hH hI hcap]

end DifferenceDensityTruncation
