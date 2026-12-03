import Binomial
import ScalarBounds
import Mathlib.Tactic.IntervalCases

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
