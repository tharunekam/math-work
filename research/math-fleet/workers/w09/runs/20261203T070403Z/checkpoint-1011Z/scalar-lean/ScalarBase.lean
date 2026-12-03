import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Convex.Function

/-!
# Scalar convex order and the one-exceptional face of MO 121687

Write n = m+1 and r = 2m. The explicit finite sums below describe
X = n Bin(r,1/n) and Y = 2 Bin(m,1/2) + r Ber(1/2), with independence
in Y. We prove convex order for all m ≥ 3, and positivity of the literal
one-exceptional polynomial after setting the common base equal to 1.

The original conjecture on all cumulative multivariate inputs remains open.
-/

namespace MO121687.Scalar

/-- The zero atom of the binomial with 2m trials and success probability 1/(m+1). -/
noncomputable def atomZero (m : ℕ) : ℝ := ((m : ℝ) / (m + 1)) ^ (2*m)

theorem atomZero_lower {m : ℕ} (hm : 0 < m) : (324:ℝ)/2401 ≤ atomZero m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hpow : (1 + (m:ℝ)⁻¹) ^ m ≤ (49:ℝ)/18 :=
    Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hpos : 0 < (1 + (m:ℝ)⁻¹) ^ m := by positivity
  have hrec := one_div_le_one_div_of_le hpos hpow
  have hid : (m:ℝ) / (m + 1) = (1 + (m:ℝ)⁻¹)⁻¹ := by
    field_simp
  rw [atomZero, Nat.mul_comm 2 m, pow_mul, hid, inv_pow]
  rw [one_div] at hrec
  norm_num at hrec
  nlinarith [sq_nonneg ((1 + (m:ℝ)⁻¹) ^ m)⁻¹,
    mul_nonneg (sub_nonneg.mpr hrec) (show 0 ≤ ((1 + (m:ℝ)⁻¹) ^ m)⁻¹ + 18/49 by positivity)]

theorem hinge_one (w : ℝ) : max (w-1) 0 ≤ (w+1)^2/8 := by
  apply max_le
  · nlinarith [sq_nonneg (w-3)]
  · positivity

theorem hinge_three (w : ℝ) : max (w-3) 0 ≤ (w+1)^2/16 := by
  apply max_le
  · nlinarith [sq_nonneg (w-7)]
  · positivity

/-- Every large size satisfies the three scalar comparisons after the explicit
binomial call formulas and the two quadratic upper bounds have been substituted. -/
theorem three_large_margins {m : ℕ} (hm : 12 ≤ m) :
    let n : ℝ := (m : ℝ) + 1
    let p := atomZero m
    n - 3/2 + n/16 < n - 2 + n*p ∧
    (n-3)/2 + 1/(2:ℝ)^m < 4*n*p-2 ∧
    n/32 < (9*n-n/(n-1))*p-n-2 := by
  dsimp only
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  have hp := atomZero_lower (m := m) (by omega)
  have hp0 : 0 ≤ atomZero m := by linarith
  have hmul := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)
    (sub_nonneg.mpr hp)
  have hp2 : (2:ℝ)^12 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have hrec := one_div_le_one_div_of_le (show (0:ℝ) < 2^12 by norm_num) hp2
  norm_num at hrec
  have hrec' : 1/(2:ℝ)^m ≤ 1/4096 := by simpa only [one_div] using hrec
  have hdiv : ((m:ℝ)+1)/((m:ℝ)+1-1) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (m:ℝ)+1-1)).2
    linarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hdiv) hp0,
    mul_nonneg (show 0 ≤ 9*((m:ℝ)+1)-2 by linarith) (sub_nonneg.mpr hp)]

#print axioms atomZero_lower
#print axioms hinge_one
#print axioms hinge_three
#print axioms three_large_margins
end MO121687.Scalar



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



namespace MO121687.Scalar
open Finset

noncomputable def call (x t : ℝ) : ℝ := max (x-t) 0
noncomputable def left (m : ℕ) (t : ℝ) : ℝ :=
  avg m (2*m) (fun k => call (((m:ℝ)+1)*k) t)
noncomputable def right (m : ℕ) (t : ℝ) : ℝ :=
  (avg 1 m (fun k => call (2*(k:ℝ)) t) +
   avg 1 m (fun k => call (2*(k:ℝ)+2*m) t))/2

theorem avg_affine (b r : ℕ) (a c : ℝ) :
    avg b r (fun k => a*(k:ℝ)+c) = a*((r:ℝ)/((b:ℝ)+1))+c := by
  rw [avg_add, avg_mul, avg_id, avg_const]

theorem right_one {m : ℕ} (hm : 1 ≤ m) :
    right m ((m:ℝ)+1) ≤ ((m:ℝ)+1)-3/2+((m:ℝ)+1)/16 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : avg 1 m (fun k => call (2*(k:ℝ)) ((m:ℝ)+1)) ≤
      avg 1 m (fun k => (1/8)*(2*(k:ℝ)-m+1)^2) := by
    apply avg_le
    intro k _
    unfold call
    rw [show 2*(k:ℝ)-((m:ℝ)+1) = (2*(k:ℝ)-m)-1 by ring]
    nlinarith [hinge_one (2*(k:ℝ)-m)]
  have h₂ : avg 1 m (fun k => call (2*(k:ℝ)+2*m) ((m:ℝ)+1)) =
      avg 1 m (fun k => 2*(k:ℝ)+((m:ℝ)-1)) := by
    apply avg_congr
    intro k _
    have hk : (0:ℝ) ≤ k := by positivity
    rw [call, max_eq_left (by linarith)]
    ring
  rw [avg_mul, fair_shifted_square] at h₁
  rw [right, h₂, avg_affine, Nat.cast_one]
  linarith

theorem right_two (m : ℕ) :
    right m (2*((m:ℝ)+1)) = (((m:ℝ)+1)-3)/2 + 1/(2:ℝ)^m := by
  have h₁ : avg 1 m (fun k => call (2*(k:ℝ)) (2*((m:ℝ)+1))) =
      avg 1 m (fun _ => 0) := by
    apply avg_congr
    intro k hk
    have hk' : (k:ℝ) ≤ m := by exact_mod_cast hk
    exact max_eq_right (by linarith)
  have h₂ : avg 1 m (fun k => call (2*(k:ℝ)+2*m) (2*((m:ℝ)+1))) =
      avg 1 m (fun k => (2*(k:ℝ)+(-2)) + (if k=0 then 2 else 0)) := by
    apply avg_congr
    intro k _
    cases k with
    | zero => simp [call]
    | succ k =>
      have hk : (0:ℝ) ≤ k := by positivity
      simp only [Nat.cast_add_one, Nat.succ_ne_zero, if_false, add_zero, call]
      rw [max_eq_left (by linarith)]
      ring
  rw [right, h₁, avg_const, h₂, avg_add, avg_affine, avg_atom _ _ 0 (Nat.zero_le m)]
  simp only [mass, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_pow, mul_one]
  norm_num
  ring

theorem right_three (m : ℕ) :
    right m (3*((m:ℝ)+1)) ≤ ((m:ℝ)+1)/32 := by
  have h₁ : avg 1 m (fun k => call (2*(k:ℝ)) (3*((m:ℝ)+1))) =
      avg 1 m (fun _ => 0) := by
    apply avg_congr
    intro k hk
    have hk' : (k:ℝ) ≤ m := by exact_mod_cast hk
    have hm : (0:ℝ) ≤ m := by positivity
    exact max_eq_right (by linarith)
  have h₂ : avg 1 m (fun k => call (2*(k:ℝ)+2*m) (3*((m:ℝ)+1))) ≤
      avg 1 m (fun k => (1/16)*(2*(k:ℝ)-m+1)^2) := by
    apply avg_le
    intro k _
    unfold call
    rw [show 2*(k:ℝ)+2*m-3*((m:ℝ)+1) = (2*(k:ℝ)-m)-3 by ring]
    nlinarith [hinge_three (2*(k:ℝ)-m)]
  rw [avg_mul, fair_shifted_square] at h₂
  rw [right, h₁, avg_const]
  linarith

theorem mass_zero (m : ℕ) : mass m (2*m) 0 = atomZero m := by
  simp [mass, atomZero, div_pow]

/-- The first three binomial atoms expressed relative to the zero atom. -/
theorem mass_ratio {m r k : ℕ} (hk : k ≤ r) :
    mass m r k * (m:ℝ)^k = (r.choose k : ℝ)*mass m r 0 := by
  unfold mass
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  calc
    _ = (r.choose k : ℝ) * ((m:ℝ)^(r-k)*(m:ℝ)^k) / ((m:ℝ)+1)^r := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]; ring

theorem mass_one {m : ℕ} (hm : 0 < m) : mass m (2*m) 1 = 2*atomZero m := by
  have h := mass_ratio (m := m) (r := 2*m) (k := 1) (by omega)
  rw [mass_zero, Nat.choose_one_right, pow_one] at h
  push_cast at h
  have h0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply mul_right_cancel₀ h0
  nlinarith

theorem mass_two {m : ℕ} (hm : 0 < m) :
    mass m (2*m) 2 = (2-1/(m:ℝ))*atomZero m := by
  have hc := Nat.choose_succ_right_eq (2*m) 1
  have hc' : ((2*m).choose 2 : ℝ)*2 = (2*(m:ℝ))*(2*(m:ℝ)-1) := by
    rw [Nat.choose_one_right] at hc
    have h : 1 ≤ 2*m := by omega
    exact_mod_cast (show (2*m).choose 2 * 2 = (2*m)*(2*m-1) from hc)
  have h := mass_ratio (m := m) (r := 2*m) (k := 2) (by omega)
  rw [mass_zero] at h
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply mul_right_cancel₀ (pow_ne_zero 2 hm')
  rw [h]
  field_simp
  linear_combination (atomZero m/2)*hc'

private theorem left_affine (m : ℕ) (t : ℝ) :
    avg m (2*m) (fun k => ((m:ℝ)+1)*k + (-t)) = 2*(m:ℝ)-t := by
  rw [avg_affine, Nat.cast_mul, Nat.cast_two]
  field_simp
  ring

theorem left_one {m : ℕ} (hm : 0 < m) :
    left m ((m:ℝ)+1) = ((m:ℝ)+1)-2+((m:ℝ)+1)*atomZero m := by
  let n := (m:ℝ)+1
  change avg m (2*m) (fun k => call (n*k) n) = n-2+n*atomZero m
  have h : ∀ k : ℕ, call (n*k) n = (n*k+(-n)) + (if k=0 then n else 0) := by
    intro k
    have hn : 0 ≤ n := by dsimp [n]; positivity
    cases k with
    | zero => simp [call, max_eq_right (by linarith : -n ≤ 0)]
    | succ k =>
      have hk : (0:ℝ) ≤ k := by positivity
      simp only [call, Nat.cast_add_one, Nat.succ_ne_zero, if_false, add_zero]
      rw [max_eq_left (by nlinarith [mul_nonneg hn hk])]
      ring
  simp_rw [h]
  rw [avg_add, left_affine, avg_atom _ _ 0 (by omega), mass_zero]
  dsimp [n]
  ring

theorem left_two {m : ℕ} (hm : 0 < m) :
    left m (2*((m:ℝ)+1)) = 4*((m:ℝ)+1)*atomZero m-2 := by
  let n := (m:ℝ)+1
  change avg m (2*m) (fun k => call (n*k) (2*n)) = 4*n*atomZero m-2
  have h : ∀ k : ℕ, call (n*k) (2*n) = (n*k+(-(2*n))) +
      ((if k=0 then 2*n else 0)+(if k=1 then n else 0)) := by
    intro k
    have hn : 0 ≤ n := by dsimp [n]; positivity
    rcases k with _ | (_ | k)
    · simp [call, max_eq_right (by linarith : -(2*n) ≤ 0)]
    · simp [call]; rw [max_eq_right (by linarith)]; ring
    · have hk : (0:ℝ) ≤ k := by positivity
      simp only [call, Nat.cast_add_one]
      simp [max_eq_left (by nlinarith [mul_nonneg hn hk] : 0 ≤ n*((k:ℝ)+1+1)-2*n)]
      ring
  simp_rw [h]
  rw [avg_add, left_affine, avg_add, avg_atom _ _ 0 (by omega), avg_atom _ _ 1 (by omega),
    mass_zero, mass_one hm]
  dsimp [n]
  ring

theorem left_three {m : ℕ} (hm : 0 < m) :
    left m (3*((m:ℝ)+1)) =
      (9*((m:ℝ)+1)-((m:ℝ)+1)/(((m:ℝ)+1)-1))*atomZero m-((m:ℝ)+1)-2 := by
  let n := (m:ℝ)+1
  change avg m (2*m) (fun k => call (n*k) (3*n)) = (9*n-n/(n-1))*atomZero m-n-2
  have h : ∀ k : ℕ, call (n*k) (3*n) = (n*k+(-(3*n))) +
      ((if k=0 then 3*n else 0)+((if k=1 then 2*n else 0)+(if k=2 then n else 0))) := by
    intro k
    have hn : 0 ≤ n := by dsimp [n]; positivity
    rcases k with _ | (_ | (_ | k))
    · simp [call, max_eq_right (by linarith : -(3*n) ≤ 0)]
    · simp [call]; rw [max_eq_right (by linarith)]; ring
    · norm_num [call]; rw [max_eq_right (by linarith)]; ring
    · have hk : (0:ℝ) ≤ k := by positivity
      simp only [call, Nat.cast_add_one]
      simp [max_eq_left (by nlinarith [mul_nonneg hn hk] : 0 ≤ n*((k:ℝ)+1+1+1)-3*n)]
      ring
  simp_rw [h]
  rw [avg_add, left_affine, avg_add, avg_add, avg_atom _ _ 0 (by omega),
    avg_atom _ _ 1 (by omega), avg_atom _ _ 2 (by omega), mass_zero, mass_one hm, mass_two hm]
  dsimp [n]
  rw [add_sub_cancel_right]
  ring

theorem all_three_endpoints {m : ℕ} (hm : 3 ≤ m) :
    let n := (m:ℝ)+1
    right m n ≤ left m n ∧ right m (2*n) ≤ left m (2*n) ∧ right m (3*n) ≤ left m (3*n) := by
  dsimp only
  rw [left_one (by omega), left_two (by omega), left_three (by omega), right_two]
  have h₁ := right_one (m := m) (by omega)
  have h₃ := right_three m
  by_cases hl : 12 ≤ m
  · obtain ⟨a,b,c⟩ := three_large_margins hl
    exact ⟨h₁.trans a.le,b.le,h₃.trans c.le⟩
  · by_cases h4 : m=3
    · subst m
      norm_num [right, avg, Finset.sum_range_succ, mass, call, atomZero, Nat.choose]
    · refine ⟨h₁.trans ?_, ?_, h₃.trans ?_⟩ <;>
        interval_cases m <;> norm_num [atomZero] at *

#print axioms left_three
#print axioms right_two
#print axioms all_three_endpoints
end MO121687.Scalar



namespace MO121687.Scalar

/-- A call at an intermediate strike lies below the chord between two strikes. -/
private theorem chord {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) (y : ℝ) :
    (b-a)*call y t ≤ (b-t)*call y a + (t-a)*call y b := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (y-a) (0:ℝ)) (sub_nonneg.mpr hb)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (y-b) (0:ℝ)) (sub_nonneg.mpr ha)
  have h₃ := mul_nonneg (sub_nonneg.mpr hb) (le_max_right (y-a) (0:ℝ))
  have h₄ := mul_nonneg (sub_nonneg.mpr ha) (le_max_right (y-b) (0:ℝ))
  unfold call at *
  rcases le_total (y-t) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

private theorem chord_eq {a b t y : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hy : y ≤ a ∨ b ≤ y) :
    (b-a)*call y t = (b-t)*call y a + (t-a)*call y b := by
  unfold call
  rcases hy with hy | hy
  · rw [max_eq_right (by linarith : y-t ≤ 0), max_eq_right (by linarith : y-a ≤ 0),
       max_eq_right (by linarith : y-b ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ y-t), max_eq_left (by linarith : 0 ≤ y-a),
       max_eq_left (by linarith : 0 ≤ y-b)]
    ring

private theorem avg_chord (b r : ℕ) (y : ℕ → ℝ) {a c t : ℝ} (ha : a ≤ t) (hc : t ≤ c) :
    (c-a)*avg b r (fun k => call (y k) t) ≤
    (c-t)*avg b r (fun k => call (y k) a)+(t-a)*avg b r (fun k => call (y k) c) := by
  rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add]
  exact avg_le fun k _ => chord ha hc (y k)

private theorem right_chord (m : ℕ) {a c t : ℝ} (ha : a ≤ t) (hc : t ≤ c) :
    (c-a)*right m t ≤ (c-t)*right m a+(t-a)*right m c := by
  have h := avg_chord 1 m (fun k => 2*(k:ℝ)) ha hc
  have g := avg_chord 1 m (fun k => 2*(k:ℝ)+2*m) ha hc
  unfold right
  linarith

private theorem grid_segment (m i : ℕ) {t : ℝ}
    (ha : (i:ℝ)*((m:ℝ)+1) ≤ t) (hb : t ≤ ((i:ℝ)+1)*((m:ℝ)+1))
    (ea : right m ((i:ℝ)*((m:ℝ)+1)) ≤ left m ((i:ℝ)*((m:ℝ)+1)))
    (eb : right m (((i:ℝ)+1)*((m:ℝ)+1)) ≤ left m (((i:ℝ)+1)*((m:ℝ)+1))) :
    right m t ≤ left m t := by
  let n : ℝ := (m:ℝ)+1
  let a : ℝ := (i:ℝ)*n
  let b : ℝ := ((i:ℝ)+1)*n
  change a ≤ t at ha
  change t ≤ b at hb
  change right m a ≤ left m a at ea
  change right m b ≤ left m b at eb
  have hi : ∀ k : ℕ, n*k ≤ a ∨ b ≤ n*k := by
    intro k
    rcases le_or_gt k i with h | h
    · left
      have h' : (k:ℝ) ≤ i := by exact_mod_cast h
      dsimp [a]
      rw [mul_comm (i:ℝ)]
      exact mul_le_mul_of_nonneg_left h' (by dsimp [n]; positivity)
    · right
      have h' : (i:ℝ)+1 ≤ k := by exact_mod_cast h
      dsimp [b]
      rw [mul_comm ((i:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left h' (by dsimp [n]; positivity)
  have hl : (b-a)*left m t = (b-t)*left m a+(t-a)*left m b := by
    unfold left
    rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add]
    apply avg_congr
    exact fun k _ => chord_eq ha hb (hi k)
  have hr := right_chord m ha hb
  have h₁ := mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr hb)
  have h₂ := mul_le_mul_of_nonneg_left eb (sub_nonneg.mpr ha)
  have hpos : 0 < b-a := by
    dsimp [a,b,n]
    have : (0:ℝ) ≤ m := by positivity
    nlinarith
  apply (mul_le_mul_iff_right₀ hpos).1
  linarith

private theorem nonpos_strike (m : ℕ) {t : ℝ} (ht : t ≤ 0) : right m t = left m t := by
  have h₁ : ∀ k : ℕ, call (2*(k:ℝ)) t = 2*(k:ℝ)+(-t) := by
    intro k
    have hk : (0:ℝ) ≤ k := by positivity
    exact max_eq_left (by linarith)
  have h₂ : ∀ k : ℕ, call (2*(k:ℝ)+2*m) t = 2*(k:ℝ)+(2*m-t) := by
    intro k
    unfold call
    have hk : (0:ℝ) ≤ k := by positivity
    have hm : (0:ℝ) ≤ m := by positivity
    rw [max_eq_left (by linarith)]
    ring
  have h₃ : ∀ k : ℕ, call (((m:ℝ)+1)*k) t = ((m:ℝ)+1)*k+(-t) := by
    intro k
    apply max_eq_left
    have : 0 ≤ ((m:ℝ)+1)*k := by positivity
    linarith
  unfold right left
  simp_rw [h₁,h₂,h₃]
  rw [avg_affine, avg_affine, left_affine, Nat.cast_one]
  ring

private theorem high_strike (m : ℕ) {t : ℝ} (ht : 4*((m:ℝ)+1) ≤ t) : right m t ≤ left m t := by
  have hz (s : ℕ → ℝ) (h : ∀ k, k ≤ m → s k ≤ t) :
      avg 1 m (fun k => call (s k) t) = 0 := by
    calc
      _ = avg 1 m (fun _ => 0) :=
        avg_congr fun k hk => max_eq_right (sub_nonpos.mpr (h k hk))
      _ = 0 := avg_const .. 
  have h₁ := hz (fun k => 2*(k:ℝ)) (by
    intro k hk; have : (k:ℝ) ≤ m := by exact_mod_cast hk
    have : (0:ℝ) ≤ m := by positivity
    linarith)
  have h₂ := hz (fun k => 2*(k:ℝ)+2*m) (by
    intro k hk; have : (k:ℝ) ≤ m := by exact_mod_cast hk
    linarith)
  rw [right,h₁,h₂,zero_add,zero_div,left,← avg_const m (2*m) 0]
  exact avg_le fun _ _ => le_max_right _ _

/-- With n=m+1, this is the explicit finite-binomial-sum call inequality at
every real strike, for every n at least four. -/
theorem scalar_stop_loss {m : ℕ} (hm : 3 ≤ m) (t : ℝ) : right m t ≤ left m t := by
  let n : ℝ := (m:ℝ)+1
  obtain ⟨h₁,h₂,h₃⟩ := all_three_endpoints hm
  have h₀ := (nonpos_strike m (t := 0) le_rfl).le
  have h₄ := high_strike m (t := 4*n) le_rfl
  rcases le_total t 0 with h | h
  · exact (nonpos_strike m h).le
  rcases le_total t n with h' | h'
  · apply grid_segment m 0
    all_goals (norm_num [n] at *; assumption)
  rcases le_total t (2*n) with h'' | h''
  · apply grid_segment m 1
    all_goals (norm_num [n] at *; assumption)
  rcases le_total t (3*n) with h''' | h'''
  · apply grid_segment m 2
    all_goals (norm_num [n] at *; assumption)
  rcases le_total t (4*n) with h'''' | h''''
  · apply grid_segment m 3
    all_goals (norm_num [n] at *; assumption)
  · exact high_strike m h''''

#print axioms scalar_stop_loss
end MO121687.Scalar



namespace MO121687.Scalar
open Finset

private theorem hockey (a k : ℕ) :
    ∑ j ∈ range a, j.choose k = a.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ']; omega

/-- A binomial coefficient of order k+2 is a positive linear combination of
integer calls, with explicit coefficients. -/
theorem choose_hinges (D a k : ℕ) (ha : a ≤ D) :
    ∑ j ∈ range D, j.choose k * (a - (j+1)) = a.choose (k+2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h (j : ℕ) : a+1-(j+1) = a-(j+1) + (if j<a then 1 else 0) := by
      split <;> omega
    simp_rw [h, Nat.mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ih (by omega)]
    have hcut : (∑ j ∈ range D, if j<a then j.choose k else 0) = ∑ j ∈ range a, j.choose k := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hcut,hockey]
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ' a (k+1)).symm

/-- Difference of the two normalized expectations on natural-valued atoms. -/
noncomputable def gap (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg m (2*m) (fun k => f ((m+1)*k)) -
    (avg 1 m (fun k => f (2*k)) + avg 1 m (fun k => f (2*k+2*m)))/2

private theorem gap_congr {m : ℕ} {f g : ℕ → ℝ}
    (h : ∀ a, a ≤ (m+1)*(2*m) → f a = g a) (hm : 1 ≤ m) :
    gap m f = gap m g := by
  have hr : 4*m ≤ (m+1)*(2*m) := by nlinarith [Nat.mul_le_mul_left m hm]
  have h₁ : avg m (2*m) (fun k => f ((m+1)*k)) = avg m (2*m) (fun k => g ((m+1)*k)) :=
    avg_congr fun k hk => h _ (Nat.mul_le_mul_left _ hk)
  have h₂ : avg 1 m (fun k => f (2*k)) = avg 1 m (fun k => g (2*k)) :=
    avg_congr fun k hk => h _ (by omega)
  have h₃ : avg 1 m (fun k => f (2*k+2*m)) = avg 1 m (fun k => g (2*k+2*m)) :=
    avg_congr fun k hk => h _ (by omega)
  unfold gap
  rw [h₁,h₂,h₃]

private theorem gap_add (m : ℕ) (f g : ℕ → ℝ) :
    gap m (fun k => f k+g k) = gap m f+gap m g := by
  unfold gap
  simp only [avg_add]
  ring

private theorem gap_mul (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    gap m (fun k => c*f k) = c*gap m f := by
  unfold gap
  simp only [avg_mul]
  ring

private theorem gap_const (m : ℕ) (c : ℝ) : gap m (fun _ => c) = 0 := by
  simp only [gap, avg_const]
  ring

private theorem gap_sum (m D : ℕ) (F : ℕ → ℕ → ℝ) :
    gap m (fun k => ∑ j ∈ range D, F j k) = ∑ j ∈ range D, gap m (F j) := by
  induction D with
  | zero => simp [gap_const]
  | succ D ih => simp only [sum_range_succ, gap_add, ih]

private theorem call_cast (a s : ℕ) : call (a:ℝ) (s:ℝ) = ((a-s:ℕ):ℝ) := by
  rcases le_or_gt s a with h | h
  · rw [Nat.cast_sub h,call,max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,call,max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast h.le)

private theorem gap_call (m s : ℕ) :
    gap m (fun a => ((a-s:ℕ):ℝ)) = left m (s:ℝ)-right m (s:ℝ) := by
  simp only [gap,left,right,←call_cast, Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_two]

private theorem gap_id (m : ℕ) : gap m (fun a => (a:ℝ)) = 0 := by
  have h := gap_call m 0
  simp only [Nat.sub_zero,Nat.cast_zero,nonpos_strike m (t:=0) le_rfl,sub_self] at h
  exact h

private theorem gap_reflected_call {m : ℕ} (hm : 3 ≤ m) (s : ℕ) :
    0 ≤ gap m (fun a => ((((m+1)*(2*m)-a)-s:ℕ):ℝ)) := by
  set D := (m+1)*(2*m)
  set t := D-s
  have he : gap m (fun a => (((D-a)-s:ℕ):ℝ)) =
      gap m (fun a => (((a-t:ℕ):ℝ)) + ((t:ℝ)+(-1)*(a:ℝ))) := by
    apply gap_congr (hm := by omega)
    intro a ha
    have ht : D-a-s = t-a := by dsimp [t]; omega
    rw [ht]
    rcases le_total a t with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
  rw [he, gap_add, gap_add, gap_const, gap_mul, gap_id,gap_call]
  have h := scalar_stop_loss hm (t:ℝ)
  linarith

/-- Comparison of every coefficient in the binomial basis, including reflection.
The first inequality uses the high exceptional coordinate, the second the low one. -/
theorem both_choose_gaps {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    0 ≤ gap m (fun a => (a.choose k : ℝ)) ∧
    0 ≤ gap m (fun a => (((m+1)*(2*m)-a).choose k : ℝ)) := by
  let D := (m+1)*(2*m)
  rcases k with _ | (_ | k)
  · simp [gap_const]
  · change 0 ≤ gap m (fun a => (a.choose 1 : ℝ)) ∧ 0 ≤ gap m (fun a => ((D-a).choose 1 : ℝ))
    simp only [Nat.choose_one_right, gap_id, le_refl, true_and]
    have he : gap m (fun a => ((D-a:ℕ):ℝ)) = gap m (fun a => (D:ℝ)+(-1)*(a:ℝ)) := by
      apply gap_congr (hm := by omega)
      intro a ha
      rw [Nat.cast_sub ha]
      ring
    change 0 ≤ gap m (fun a => ((D-a:ℕ):ℝ))
    rw [he, gap_add, gap_const, gap_mul, gap_id]
    norm_num
  · have aux (v : ℕ → ℕ) (hv : ∀ a, a ≤ D → v a ≤ D)
        (hc : ∀ j, j < D → 0 ≤ gap m (fun a => ((v a-(j+1):ℕ):ℝ))) :
        0 ≤ gap m (fun a => ((v a).choose (k+2) : ℝ)) := by
      have he : gap m (fun a => ((v a).choose (k+2) : ℝ)) =
          gap m (fun a => ∑ j ∈ range D, (j.choose k:ℝ)*((v a-(j+1):ℕ):ℝ)) := by
        apply gap_congr (hm := by omega)
        intro a ha
        exact_mod_cast (choose_hinges D (v a) k (hv a ha)).symm
      rw [he, gap_sum]
      apply sum_nonneg
      intro j hj
      rw [gap_mul]
      exact mul_nonneg (by positivity) (hc j (mem_range.mp hj))
    constructor
    · apply aux (fun a => a) (fun _ ha => ha)
      intro j _
      rw [gap_call]
      exact sub_nonneg.mpr (scalar_stop_loss hm _)
    · apply aux (fun a => D-a) (fun a _ => Nat.sub_le _ _)
      intro j hj
      exact gap_reflected_call hm _

#print axioms choose_hinges
#print axioms both_choose_gaps
end MO121687.Scalar



namespace MO121687.Scalar
open Finset Polynomial

/-- The original expression after setting one input to P and the other m inputs to Q. -/
noncomputable def oneExceptional (m : ℕ) (P Q : ℝ[X]) : ℝ[X] :=
  (C (1/((m:ℝ)+1)) * (P^(m+1) + C (m:ℝ)*Q^(m+1)))^(2*m) -
  C (1/2:ℝ)*(P^(2*m)+Q^(2*m)) *
    (C (1/2:ℝ)*(P^2*Q^(2*(m-1))+Q^(2*m)))^m

noncomputable def polyAvg (b r : ℕ) (F : ℕ → ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (r+1), C (mass b r k) * F k

private theorem binomial_poly (b r : ℕ) (A B : ℝ[X]) :
    (C (1/((b:ℝ)+1))*(A+C (b:ℝ)*B))^r =
      polyAvg b r (fun k => A^k*B^(r-k)) := by
  rw [mul_pow, add_pow A, mul_sum]
  unfold polyAvg
  apply sum_congr rfl
  intro k _
  simp only [mass, div_eq_mul_inv, one_mul, ← inv_pow, map_mul, map_pow,
    Polynomial.C_eq_natCast, mul_pow]
  ring

private theorem polyAvg_congr {b r : ℕ} {F G : ℕ → ℝ[X]}
    (h : ∀ k, k ≤ r → F k = G k) : polyAvg b r F = polyAvg b r G :=
  sum_congr rfl fun k hk => congrArg (C (mass b r k) * ·) (h k (mem_range_succ_iff.mp hk))

private theorem polyAvg_const_mul (b r : ℕ) (P : ℝ[X]) (F : ℕ → ℝ[X]) :
    P*polyAvg b r F = polyAvg b r (fun k => P*F k) := by
  simp only [polyAvg, mul_sum, mul_left_comm]

private theorem polyAvg_coeff (b r : ℕ) (v : ℕ → ℕ) (k : ℕ) :
    (polyAvg b r (fun j => (X+1)^(v j))).coeff k = avg b r (fun j => ((v j).choose k : ℝ)) := by
  simp [polyAvg,avg,Polynomial.coeff_X_add_one_pow]

noncomputable def faceMeasure (m : ℕ) (v : ℕ → ℕ) : ℝ[X] :=
  polyAvg m (2*m) (fun j => (X+1)^v ((m+1)*j)) -
  C (1/2:ℝ)*(polyAvg 1 m (fun j => (X+1)^v (2*j)) +
             polyAvg 1 m (fun j => (X+1)^v (2*j+2*m)))

private theorem faceMeasure_coeff (m : ℕ) (v : ℕ → ℕ) (k : ℕ) :
    (faceMeasure m v).coeff k = gap m (fun a => ((v a).choose k : ℝ)) := by
  simp only [faceMeasure,gap,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_add,
    polyAvg_coeff]
  ring

private theorem exceptional_high (m : ℕ) :
    oneExceptional m (X+1) 1 = faceMeasure m id := by
  let T : ℝ[X] := X+1
  let R := polyAvg 1 m (fun j => T^(2*j))
  have hl : (C (1/((m:ℝ)+1))*(T^(m+1)+C (m:ℝ)))^(2*m) =
      polyAvg m (2*m) (fun j => T^((m+1)*j)) := by
    simpa [←pow_mul] using binomial_poly m (2*m) (T^(m+1)) 1
  have hr : (C (1/2:ℝ)*(T^2+1))^m = R := by
    calc
      _ = polyAvg 1 m (fun k => (T^2)^k*(1:ℝ[X])^(m-k)) := by
        simpa [one_add_one_eq_two] using binomial_poly 1 m (T^2) 1
      _ = R := by
        apply polyAvg_congr
        intro k _
        rw [one_pow,mul_one,←pow_mul]
  have hshift : polyAvg 1 m (fun j => T^(2*j+2*m)) = T^(2*m)*R := by
    dsimp only [R]
    rw [polyAvg_const_mul]
    apply polyAvg_congr
    intro k _
    rw [pow_add,mul_comm]
  unfold oneExceptional faceMeasure
  simp only [one_pow,mul_one,id_eq]
  rw [hl,hr,hshift]
  ring

private theorem exceptional_low {m : ℕ} (hm : 1 ≤ m) :
    oneExceptional m 1 (X+1) = faceMeasure m (fun a => (m+1)*(2*m)-a) := by
  let T : ℝ[X] := X+1
  let D := (m+1)*(2*m)
  let R := polyAvg 1 m (fun j => T^(D-(2*j+2*m)))
  have hl : (C (1/((m:ℝ)+1))*(1+C (m:ℝ)*T^(m+1)))^(2*m) =
      polyAvg m (2*m) (fun j => T^(D-(m+1)*j)) := by
    calc
      _ = polyAvg m (2*m) (fun j => (1:ℝ[X])^j*(T^(m+1))^(2*m-j)) := by
        simpa using binomial_poly m (2*m) 1 (T^(m+1))
      _ = _ := by
        apply polyAvg_congr
        intro j _
        simp only [one_pow,one_mul,←pow_mul,Nat.mul_sub,D]
  have hr : (C (1/2:ℝ)*(T^(2*(m-1))+T^(2*m)))^m = R := by
    calc
      _ = polyAvg 1 m (fun j => (T^(2*(m-1)))^j*(T^(2*m))^(m-j)) := by
        simpa [one_add_one_eq_two] using binomial_poly 1 m (T^(2*(m-1))) (T^(2*m))
      _ = _ := by
        apply polyAvg_congr
        intro j hj
        rw [←pow_mul,←pow_mul,←pow_add]
        congr 1
        have h : 2*(m-1)*j + 2*m*(m-j) + (2*j+2*m) = D := by
          calc
            _ = 2*((m-1)+1)*j + 2*m*(m-j)+2*m := by ring
            _ = 2*m*(j+(m-j))+2*m := by rw [Nat.sub_add_cancel hm]; ring
            _ = D := by rw [Nat.add_sub_of_le hj]; dsimp [D]; ring
        omega
  have hshift : polyAvg 1 m (fun j => T^(D-2*j)) = T^(2*m)*R := by
    dsimp only [R]
    rw [polyAvg_const_mul]
    apply polyAvg_congr
    intro j hj
    rw [← pow_add]
    congr 1
    have : 4*m ≤ D := by dsimp [D]; nlinarith [Nat.mul_le_mul_left m hm]
    omega
  unfold oneExceptional faceMeasure
  simp only [one_pow,one_mul]
  rw [hl,hr,hshift]
  ring

/-- Every coefficient of both one-exceptional specializations is nonnegative
for arbitrary n=m+1≥4 and arbitrary degree k. -/
theorem oneExceptional_coeff_nonneg {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    0 ≤ (oneExceptional m (X+1) 1).coeff k ∧
    0 ≤ (oneExceptional m 1 (X+1)).coeff k := by
  rw [exceptional_high, exceptional_low (by omega),faceMeasure_coeff,faceMeasure_coeff]
  exact both_choose_gaps hm k

#print axioms binomial_poly
#print axioms oneExceptional_coeff_nonneg
end MO121687.Scalar



namespace MO121687.Scalar
open Finset

private def step (f : ℕ → ℝ) (j : ℕ) : ℝ := f (j+1)-f j

private theorem piecewise_expansion (f : ℕ → ℝ) (D a : ℕ) (ha : a ≤ D) :
    f a = (f 0 + step f 0*(a:ℝ)) +
      ∑ j ∈ range D, (step f (j+1)-step f j)*((a-(j+1):ℕ):ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h (j : ℕ) :
        (((a+1)-(j+1):ℕ):ℝ) = ((a-(j+1):ℕ):ℝ)+(if j<a then 1 else 0) := by
      split <;> exact_mod_cast (by omega : a+1-(j+1) = a-(j+1)+_)
    simp_rw [h,mul_add,mul_ite,mul_one,mul_zero]
    rw [sum_add_distrib]
    have hcut :
        (∑ j ∈ range D, if j<a then step f (j+1)-step f j else 0) = step f a - step f 0 := by
      rw [← sum_filter,← sum_range_sub (step f) a]
      congr 1
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [hcut,Nat.cast_add_one]
    have ih' := ih (by omega)
    have hd : f (a+1) = f a + step f a := by dsimp [step]; ring
    linarith

/-- Discrete convexity on the finite support suffices. The test function can
have arbitrary values past the maximum atom. -/
theorem discrete_convex_gap {m : ℕ} (hm : 3 ≤ m) (f : ℕ → ℝ)
    (hf : ∀ j, j+2 ≤ (m+1)*(2*m) → f (j+1)-f j ≤ f (j+2)-f (j+1)) :
    0 ≤ gap m f := by
  let D := (m+1)*(2*m)
  have hg : gap m f = gap m (fun a => (f 0+step f 0*(a:ℝ))+
      ∑ j ∈ range D, (step f (j+1)-step f j)*((a-(j+1):ℕ):ℝ)) :=
    gap_congr (fun a ha => piecewise_expansion f D a ha) (by omega)
  rw [hg,gap_add,gap_add,gap_const,gap_mul,gap_id,gap_sum, mul_zero,zero_add,zero_add]
  apply sum_nonneg
  intro j hj
  rw [gap_mul]
  by_cases h : j+2 ≤ D
  · rw [gap_call]
    exact mul_nonneg (sub_nonneg.mpr (hf j h)) (sub_nonneg.mpr (scalar_stop_loss hm _))
  · have hz : gap m (fun a => ((a-(j+1):ℕ):ℝ)) = gap m (fun _ => 0) := by
      apply gap_congr (hm := by omega)
      intro a ha
      have ha' : a ≤ D := ha
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    rw [hz, gap_const, mul_zero]

/-- The unrestricted-parameter convex order for the two scalar binomial laws. -/
theorem scalar_convex_order {m : ℕ} (hm : 3 ≤ m) (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) :
    0 ≤ gap m (fun a => φ (a:ℝ)) := by
  apply discrete_convex_gap hm
  intro j _
  obtain ⟨_,hconv⟩ := hφ
  have h := hconv (x := (j:ℝ)) (Set.mem_univ _) (y := (j:ℝ)+2) (Set.mem_univ _)
    (a := (1:ℝ)/2) (b := (1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*(j:ℝ)+1/2*((j:ℝ)+2) = (j:ℝ)+1 by ring] at h
  push_cast
  linarith

#print axioms discrete_convex_gap
#print axioms scalar_convex_order
end MO121687.Scalar


