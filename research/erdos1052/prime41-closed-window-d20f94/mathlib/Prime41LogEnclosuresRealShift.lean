import Mathlib.Data.Real.Basic
import Prime41LogEnclosuresIntegerRotation
import Prime41LogEnclosuresEndpoints

set_option exponentiation.threshold 5612834

/-! Interpret the integer cross-product certificate on the positive reals. -/

namespace Erdos1052.Prime41LogEnclosures

private theorem closed_of_real_ratio (h v i j : ℕ)
    (hw : 1 - 1 / (2:ℝ)^761 ≤ ((h*41^v*2^i : ℕ):ℝ) / ((2^j : ℕ):ℝ) ∧
      ((h*41^v*2^i : ℕ):ℝ) / ((2^j : ℕ):ℝ) ≤ 100006 / 100000) :
    ClosedEulerShift h v i j := by
  let D : ℕ := 2^761
  let A := h*41^v*2^i
  let B : ℕ := 2^j
  have hd : 1 ≤ D := Nat.pow_pos (by decide : 0 < 2)
  have hd' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hd)
  have hb : 0 < B := Nat.pow_pos (by decide : 0 < 2)
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  have bignum : 0 < (100000:ℝ) := by exact_mod_cast (show 0 < (100000:ℕ) by decide)
  have endpt : ((D-1:ℕ):ℝ) / (D:ℝ) = 1 - 1 / (2:ℝ)^761 := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_div, div_self hd'.ne']
    simp only [D, Nat.cast_pow, Nat.cast_ofNat]
  have lo : ((D-1:ℕ):ℝ) / (D:ℝ) ≤ (A:ℝ) / (B:ℝ) := endpt.trans_le hw.1
  have hi : (A:ℝ) / (B:ℝ) ≤ (100006:ℝ) / 100000 := hw.2
  have lon : (D-1)*B ≤ A*D := by exact_mod_cast (div_le_div_iff₀ hd' hb').mp lo
  have hin : A*100000 ≤ 100006*B := by exact_mod_cast (div_le_div_iff₀ hb' bignum).mp hi
  exact ⟨by simpa only [Nat.mul_comm A D] using lon,
    by simpa only [Nat.mul_comm A 100000] using hin⟩

private theorem excluded_of_integer_rows {h v : ℕ} (z:ℤ)
    (hn : ∀ i j, ¬ ClosedEulerShift h v i j) :
    ¬ (1 - 1 / (2:ℝ)^761 ≤ (2:ℝ)^z * ((h:ℝ)*41^v) ∧
      (2:ℝ)^z * ((h:ℝ)*41^v) ≤ 100006/100000) := by
  intro hw
  cases z with
  | ofNat i =>
    apply hn i 0 (closed_of_real_ratio h v i 0 ?_)
    simpa [zpow_natCast, mul_comm, mul_left_comm, mul_assoc] using hw
  | negSucc j =>
    apply hn 0 (j+1) (closed_of_real_ratio h v 0 (j+1) ?_)
    simpa [zpow_negSucc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hw

/-- Closed real Euler exclusion for every dyadic shift of `41^v`. -/
theorem real_euler_one_of_integer (v:ℕ) (z:ℤ) (hv : 1 ≤ v) (ht : v < 1047649) :
    ¬ (1 - 1 / (2:ℝ)^761 ≤ (2:ℝ)^z * (41:ℝ)^v ∧
      (2:ℝ)^z * (41:ℝ)^v ≤ 100006/100000) := by
  simpa only [Nat.cast_one, one_mul] using
    excluded_of_integer_rows (h := 1) z (no_earlier_one hv ht)

/-- Closed real Euler exclusion for every dyadic shift of `5*41^v`. -/
theorem real_euler_five_of_integer (v:ℕ) (z:ℤ) (ht : v < 806816) :
    ¬ (1 - 1 / (2:ℝ)^761 ≤ (2:ℝ)^z * (5*(41:ℝ)^v) ∧
      (2:ℝ)^z * (5*(41:ℝ)^v) ≤ 100006/100000) := by
  simpa using excluded_of_integer_rows (h := 5) z (no_earlier_five ht)

private theorem real_hit_from_integers (h v j:ℕ)
    (hm : 100005*(2^j) < 100000*(h*41^v)) (hu : 100000*(h*41^v) < 100006*2^j) :
    (100005:ℝ)/100000 < (2:ℝ)^(-(j:ℤ)) * ((h:ℝ)*41^v) ∧
    (2:ℝ)^(-(j:ℤ)) * ((h:ℝ)*41^v) < 100006/100000 := by
  let A := h*41^v
  let B : ℕ := 2^j
  have posB : 0 < B := Nat.pow_pos (by decide : 0 < 2)
  have posB' : 0 < (B:ℝ) := by exact_mod_cast posB
  have posC : 0 < (100000:ℝ) := by exact_mod_cast (show 0 < (100000:ℕ) by decide)
  have m : 100005*B < A*100000 := by simpa only [Nat.mul_comm A 100000] using hm
  have u : A*100000 < 100006*B := by simpa only [Nat.mul_comm A 100000] using hu
  have low : (100005:ℝ)/100000 < (A:ℝ)/(B:ℝ) :=
    (div_lt_div_iff₀ posC posB').2 (by exact_mod_cast m)
  have high : (A:ℝ)/(B:ℝ) < 100006/100000 :=
    (div_lt_div_iff₀ posB' posC).2 (by exact_mod_cast u)
  have eq : (2:ℝ)^(-(j:ℤ)) * ((h:ℝ)*41^v) = (A:ℝ)/(B:ℝ) := by
    simp [A, B, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [eq]
  exact ⟨low, high⟩

/-- The first no-five shift is strictly between `1.00005` and `1.00006`. -/
theorem first_real_hit_one :
    (100005:ℝ)/100000 < (2:ℝ)^(-(5612834:ℤ)) * (41:ℝ)^1047649 ∧
    (2:ℝ)^(-(5612834:ℤ)) * (41:ℝ)^1047649 < 100006/100000 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using
    real_hit_from_integers 1 1047649 5612834
      (by simpa only [Nat.one_mul] using endpoint_one.2.1)
      (by simpa only [Nat.one_mul] using endpoint_one.2.2)

/-- The first factor-five shift is strictly between `1.00005` and `1.00006`. -/
theorem first_real_hit_five :
    (100005:ℝ)/100000 < (2:ℝ)^(-(4322561:ℤ)) * (5*(41:ℝ)^806816) ∧
    (2:ℝ)^(-(4322561:ℤ)) * (5*(41:ℝ)^806816) < 100006/100000 := by
  simpa only [Nat.cast_ofNat] using
    real_hit_from_integers 5 806816 4322561 endpoint_five.2.1 endpoint_five.2.2

private theorem below_hit : 1-1/(2:ℝ)^761 ≤ 100005/100000 := by
  have hz : 0 ≤ (2:ℝ) := by exact_mod_cast (show 0 ≤ (2:ℕ) by decide)
  have one : 1 - 1/(2:ℝ)^761 ≤ 1 := sub_le_self _ (div_nonneg zero_le_one (pow_nonneg hz _))
  have posC : 0 < (100000:ℝ) := by exact_mod_cast (show 0 < (100000:ℕ) by decide)
  apply one.trans
  apply (le_div_iff₀ posC).2
  rw [one_mul]
  exact_mod_cast (show (100000:ℕ) ≤ 100005 by decide)

/-- The least positive exponent admitting any no-five closed-interval shift. -/
theorem least_real_euler_one :
    IsLeast {v:ℕ | 1 ≤ v ∧ ∃ z:ℤ, 1-1/(2:ℝ)^761 ≤ (2:ℝ)^z*(41:ℝ)^v ∧
      (2:ℝ)^z*(41:ℝ)^v ≤ 100006/100000} 1047649 := by
  constructor
  · exact ⟨by decide, -(5612834:ℤ), below_hit.trans first_real_hit_one.1.le, first_real_hit_one.2.le⟩
  · intro v h
    rcases h with ⟨hv,z,hz⟩
    exact Nat.le_of_not_lt (fun ht => real_euler_one_of_integer v z hv ht hz)

/-- The least nonnegative exponent admitting any factor-five closed-interval shift. -/
theorem least_real_euler_five :
    IsLeast {v:ℕ | ∃ z:ℤ, 1-1/(2:ℝ)^761 ≤ (2:ℝ)^z*(5*(41:ℝ)^v) ∧
      (2:ℝ)^z*(5*(41:ℝ)^v) ≤ 100006/100000} 806816 := by
  constructor
  · exact ⟨-(4322561:ℤ), below_hit.trans first_real_hit_five.1.le, first_real_hit_five.2.le⟩
  · intro v h
    rcases h with ⟨z,hz⟩
    exact Nat.le_of_not_lt (fun ht => real_euler_five_of_integer v z ht hz)

#print axioms first_real_hit_one
#print axioms first_real_hit_five
#print axioms least_real_euler_one
#print axioms least_real_euler_five

#print axioms real_euler_one_of_integer
#print axioms real_euler_five_of_integer
end Erdos1052.Prime41LogEnclosures
