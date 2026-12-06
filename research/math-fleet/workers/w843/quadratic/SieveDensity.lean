import EulerBounds

/-! A lower density for the small-prime sieve at odd-square cutoffs. -/

namespace Fleet687.Bonferroni

open Finset Nat

noncomputable def survivalDensity (x : ℕ) : ℝ := ∏ p ∈ primesLE x, (1 - (p : ℝ)⁻¹)

theorem survivalDensity_nonneg (x : ℕ) : 0 ≤ survivalDensity x := by
  apply prod_nonneg
  intro p hp
  have one : (1 : ℝ) ≤ p := by
    exact_mod_cast (prime_of_mem_primesLE hp).one_lt.le
  apply sub_nonneg.mpr
  simpa only [one_div, inv_one] using
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) one

private theorem density_succ (x : ℕ) :
    survivalDensity (x+1) =
      (if (x+1).Prime then 1 - ((x+1 : ℕ) : ℝ)⁻¹ else 1) * survivalDensity x := by
  classical
  have outside : x+1 ∉ primesLE x := by
    intro inside
    have h := (mem_primesLE.mp inside).1
    omega
  unfold survivalDensity
  rw [primesLE_succ]
  split_ifs
  · rw [prod_insert outside]
  · simp

/-- Crossing an odd prime q loses no more square density than the telescoping
factor (q-2)/q. Even integers above two contribute no factor. -/
theorem odd_density_square (t : ℕ) (ht : 1 ≤ t) :
    1 ≤ 4 * (2*(t : ℝ)+1) * (survivalDensity (2*t+1))^2 := by
  induction t, ht using Nat.le_induction with
  | base =>
    have primes : primesLE 3 = {2, 3} := by decide
    rw [show 2*(1 : ℕ)+1 = 3 by decide]
    norm_num [survivalDensity, primes]
  | succ t ht ih =>
    have composite : ¬(2*t+1+1).Prime := by
      intro prime
      have divides : 2 ∣ 2*t+1+1 := ⟨t+1, by omega⟩
      have eq := (Nat.dvd_prime_two_le prime (by decide : 2 ≤ 2)).mp divides
      omega
    have unchanged : survivalDensity (2*t+1+1) = survivalDensity (2*t+1) := by
      rw [density_succ, if_neg composite, one_mul]
    have idx : 2*(t+1)+1 = 2*t+1+1+1 := by omega
    have outer : 2*((t+1 : ℕ) : ℝ)+1 = 2*t+3 := by push_cast; ring
    have real_idx : ((2*t+1+1+1 : ℕ) : ℝ) = 2*t+3 := by push_cast; ring
    rw [idx, density_succ, unchanged, outer]
    by_cases prime : (2*t+1+1+1).Prime
    · rw [if_pos prime, real_idx]
      have pos : 0 < 2*(t : ℝ)+3 := by positivity
      have identity : (2*(t : ℝ)+3)*(1-(2*(t : ℝ)+3)⁻¹)^2 =
          (2*(t : ℝ)+1) + (2*(t : ℝ)+3)⁻¹ := by
        field_simp [ne_of_gt pos]
        ring
      have gain : 2*(t : ℝ)+1 ≤ (2*(t : ℝ)+3)*(1-(2*(t : ℝ)+3)⁻¹)^2 := by
        rw [identity]
        exact le_add_of_nonneg_right (inv_nonneg.mpr pos.le)
      calc
        _ ≤ 4*(2*(t : ℝ)+1)*(survivalDensity (2*t+1))^2 := ih
        _ ≤ 4*((2*(t : ℝ)+3)*(1-(2*(t : ℝ)+3)⁻¹)^2)*(survivalDensity (2*t+1))^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gain (by norm_num)) (sq_nonneg _)
        _ = _ := by ring
    · rw [if_neg prime, one_mul]
      nlinarith [sq_nonneg (survivalDensity (2*t+1))]

/-- The lower Euler-product bound used to absorb arbitrary large prime factors
in the uniform Jacobsthal problem. -/
theorem density_odd_square (t : ℕ) (ht : 1 ≤ t) :
    1 / (2*(2*(t : ℝ)+1)) ≤ survivalDensity ((2*t+1)^2) := by
  have tpos : 1 ≤ 2*t*(t+1) := by nlinarith
  have estimate := odd_density_square (2*t*(t+1)) tpos
  have idx : 2*(2*t*(t+1))+1 = (2*t+1)^2 := by ring
  rw [idx] at estimate
  have square : 1 ≤ (2*(2*(t : ℝ)+1)*survivalDensity ((2*t+1)^2))^2 := by
    calc
      1 ≤ 4*(2*((2*t*(t+1) : ℕ) : ℝ)+1)*(survivalDensity ((2*t+1)^2))^2 := estimate
      _ = _ := by push_cast; ring
  apply (div_le_iff₀ (by positivity : 0 < 2*(2*(t : ℝ)+1))).mpr
  by_contra! small
  have prod : 0 ≤ survivalDensity ((2*t+1)^2) * (2*(2*(t : ℝ)+1)) :=
    mul_nonneg (survivalDensity_nonneg _) (by positivity)
  have strict := pow_lt_pow_left₀ small prod (by decide : 2 ≠ 0)
  exact (not_lt_of_ge square) (by
    simpa only [mul_comm (survivalDensity _), one_pow] using strict)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.survivalDensity_nonneg
#print axioms Fleet687.Bonferroni.odd_density_square
#print axioms Fleet687.Bonferroni.density_odd_square
