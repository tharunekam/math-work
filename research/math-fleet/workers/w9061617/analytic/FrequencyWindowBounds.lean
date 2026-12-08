import ShiftPowerAverage

/-!
The interior Fourier modes cost U^(2/5) in total. Modes near the endpoints
need only the uniform second-derivative bound. Modes outside the range of
slopes have a shifted harmonic tail.
-/

namespace Fleet687.ClassicalPairs
open Finset

theorem natural_frequency_count {u v : ℝ} (v0 : 0 ≤ v) (uv : u ≤ v) :
    ((Icc ⌈u⌉₊ ⌊v⌋₊).card:ℝ) ≤ v-u+1 := by
  by_cases nonempty : ⌈u⌉₊ ≤ ⌊v⌋₊
  · rw [Nat.card_Icc,Nat.cast_sub (by omega : ⌈u⌉₊ ≤ ⌊v⌋₊+1)]
    push_cast
    linarith [Nat.le_ceil u,Nat.floor_le v0]
  · rw [Nat.card_Icc, Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    linarith

theorem exterior_mode_sum (K : ℕ) :
    ∑ k ∈ Ico 1 K, 1/(k:ℝ) ≤ 4*(K:ℝ)^((1:ℝ)/4) := by
  have p := sum_shift_power K (p:=(1:ℝ)/4) (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ k ∈ Ico 1 K, (k:ℝ)^((1:ℝ)/4-1) := by
      apply Finset.sum_le_sum
      intro k hk
      have h : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      rw [one_div,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    _ ≤ (K:ℝ)^((1:ℝ)/4)/((1:ℝ)/4) := p
    _ = _ := by ring

theorem interior_error_total {U P C : ℝ} (hU : 1 ≤ U) (hP : 0<P) :
    P*(C*U/P+1)*U^(-(3:ℝ)/5) ≤ C*U^((2:ℝ)/5)+P*U^(-(1:ℝ)/2) := by
  have up : 0<U := by linarith
  have scale : U*U^(-(3:ℝ)/5)=U^((2:ℝ)/5) := by
    rw [show (2:ℝ)/5=1+(-(3:ℝ)/5) by norm_num,Real.rpow_add up,Real.rpow_one]
  calc
    _ = C*(U*U^(-(3:ℝ)/5))+P*U^(-(3:ℝ)/5) := by field_simp [hP.ne'] <;> ring
    _ ≤ _ := by
      rw [scale]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU
        (by norm_num)) hP.le) _

theorem endpoint_error_total {U P C : ℝ} (hU : 1 ≤ U) (hP : 0<P) (hC : 0 ≤ C) :
    P*(C*(U/P)*U^(-(2:ℝ)/5)+1)*U^(-(1:ℝ)/2) ≤
      C*U^((2:ℝ)/5)+P*U^(-(1:ℝ)/2) := by
  have up : 0<U := by linarith
  have first : U*U^(-(2:ℝ)/5)*U^(-(1:ℝ)/2)=U^((1:ℝ)/10) := by
    rw [show U*U^(-(2:ℝ)/5)=U^(1+(-(2:ℝ)/5)) by rw [Real.rpow_add up,Real.rpow_one],
      ←Real.rpow_add up]
    norm_num
  calc
    _ = C*(U*U^(-(2:ℝ)/5)*U^(-(1:ℝ)/2))+P*U^(-(1:ℝ)/2) := by
      field_simp [hP.ne'] <;> ring
    _ ≤ _ := by
      rw [first]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU
        (by norm_num)) hC) _

#print axioms natural_frequency_count
#print axioms interior_error_total
#print axioms endpoint_error_total
end Fleet687.ClassicalPairs
