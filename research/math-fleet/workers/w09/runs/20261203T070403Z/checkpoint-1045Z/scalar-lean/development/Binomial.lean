import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace MO121687.Scalar
open Finset

/-- Mass of k successes in r independent trials with success probability 1/(b+1). -/
noncomputable def mass (b r k : ℕ) : ℝ :=
  (r.choose k : ℝ) * (b : ℝ) ^ (r - k) / ((b : ℝ) + 1)^r

noncomputable def avg (b r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (r+1), mass b r k * f k

theorem mass_nonneg (b r k : ℕ) : 0 ≤ mass b r k := by unfold mass; positivity

theorem avg_congr {b r : ℕ} {f g : ℕ → ℝ} (h : ∀ k, k ≤ r → f k = g k) :
    avg b r f = avg b r g := by
  apply sum_congr rfl
  intro k hk
  rw [h k (mem_range_succ_iff.mp hk)]

theorem avg_le {b r : ℕ} {f g : ℕ → ℝ} (h : ∀ k, k ≤ r → f k ≤ g k) :
    avg b r f ≤ avg b r g :=
  sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k (mem_range_succ_iff.mp hk)) (mass_nonneg ..)

theorem avg_add (b r : ℕ) (f g : ℕ → ℝ) :
    avg b r (fun k => f k + g k) = avg b r f + avg b r g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_mul (b r : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg b r (fun k => c*f k) = c * avg b r f := by
  simp only [avg, mul_left_comm (mass b r _) c, mul_sum]

theorem avg_const (b r : ℕ) (c : ℝ) : avg b r (fun _ => c) = c := by
  have hs := (add_pow (1:ℝ) (b:ℝ) r).symm
  simp only [one_pow, one_mul] at hs
  rw [add_comm (1:ℝ) (b:ℝ)] at hs
  have h : ((b:ℝ)+1)^r ≠ 0 := by positivity
  unfold avg mass
  rw [← sum_mul]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  simp_rw [mul_comm (↑(r.choose _) : ℝ) _]
  rw [hs, mul_inv_cancel₀ h, one_mul]

theorem avg_atom (b r i : ℕ) (hi : i ≤ r) (c : ℝ) :
    avg b r (fun k => if k = i then c else 0) = mass b r i * c := by
  simp [avg, mul_ite, hi]

theorem avg_size_bias (b r : ℕ) (f : ℕ → ℝ) :
    avg b (r+1) (fun k => (k:ℝ)*f k) =
      ((r:ℝ)+1)/((b:ℝ)+1) * avg b r (fun k => f (k+1)) := by
  unfold avg
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro k _
  have hc : ((r:ℝ)+1) * (r.choose k : ℝ) =
      ((r+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq r k
  unfold mass
  rw [Nat.add_sub_add_right, Nat.cast_add_one, pow_succ]
  have h : (b:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination -((b:ℝ)^(r-k)*f (k+1))*hc

theorem avg_id (b r : ℕ) : avg b r (fun k => (k:ℝ)) = (r:ℝ) / ((b:ℝ)+1) := by
  cases r with
  | zero => simp [avg, mass]
  | succ r =>
    have h := avg_size_bias b r (fun _ => 1)
    simpa [avg_const] using h

theorem avg_falling_two (b r : ℕ) :
    avg b r (fun k => (k:ℝ)*((k:ℝ)-1)) = (r:ℝ)*((r:ℝ)-1)/((b:ℝ)+1)^2 := by
  cases r with
  | zero => simp [avg, mass]
  | succ r =>
    rw [avg_size_bias]
    simp only [Nat.cast_add_one, add_sub_cancel_right, avg_id]
    field_simp

/-- The quadratic moment used to majorize the two outside calls. -/
theorem fair_shifted_square (m : ℕ) :
    avg 1 m (fun k => (2*(k:ℝ)-(m:ℝ)+1)^2) = m+1 := by
  calc
    _ = avg 1 m (fun k => 4*((k:ℝ)*((k:ℝ)-1)) +
        ((8-4*(m:ℝ))*(k:ℝ) + (1-(m:ℝ))^2)) := by
      apply avg_congr
      intros
      ring
    _ = _ := by
      simp only [avg_add, avg_mul, avg_falling_two, avg_id, avg_const, Nat.cast_one]
      ring

#print axioms avg_size_bias
#print axioms fair_shifted_square
end MO121687.Scalar
