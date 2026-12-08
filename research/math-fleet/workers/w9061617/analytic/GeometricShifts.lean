import Mathlib

namespace Fleet687.ClassicalPairs
open Finset

private theorem geometric_shift_product (W : ℝ) (r : ℕ) :
    (∏ i ∈ range r, W^(2^i)) = W^(2^r-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ,ih,←pow_add]
    congr 1
    have pos : 0 < 2^r := pow_pos (by decide) _
    rw [pow_succ (2:ℕ) r]
    omega

/-- Choose integer shift lengths by rounding geometric scales upward.
The products preserve both square-root weights throughout the whole box. -/
theorem choose_geometric_shifts {W : ℝ} (w : 0 < W) (small : W ≤ 1) {P r : ℕ}
    (fits : ∀ i, i < r → ((W^(2^i))⁻¹)^2 ≤ P) :
    ∃ H : ℕ → ℕ, (∀ i, 0 < H i) ∧ (∀ i, i < r → H i ≤ P) ∧
      (∀ i, i < r → 1/(H i : ℝ) ≤ W^(2^(i+1))) ∧
      (∏ i ∈ range r, Real.sqrt (H i)) ≤ 2^r / W^(2^r-1) ∧
      (∏ i ∈ range r, 2/Real.sqrt (H i)) ≤ 2^r * W^(2^r-1) := by
  let y := fun i : ℕ ↦ W^(2^i)
  let H := fun i : ℕ ↦ ⌈(y i)⁻¹^2⌉₊
  have yp (i : ℕ) : 0 < y i := pow_pos w _
  have d (i : ℕ) : 1 ≤ (y i)⁻¹ := (one_le_inv₀ (yp i)).2 (pow_le_one₀ w.le small)
  have hp (i : ℕ) : 0 < H i := Nat.ceil_pos.mpr (sq_pos_of_pos (inv_pos.mpr (yp i)))
  have lo (i : ℕ) : ((y i)⁻¹)^2 ≤ (H i : ℝ) := Nat.le_ceil _
  have hi (i : ℕ) : (H i : ℝ) ≤ (2*(y i)⁻¹)^2 := by
    have upper := (Nat.ceil_lt_add_one (sq_nonneg (y i)⁻¹)).le
    change (⌈(y i)⁻¹^2⌉₊ : ℝ) ≤ _
    nlinarith [upper,d i,sq_nonneg ((y i)⁻¹-1)]
  refine ⟨H,hp,fun i ih ↦ Nat.ceil_le.mpr (fits i ih),?_,?_,?_⟩
  · intro i _
    have bound := inv_anti₀ (sq_pos_of_pos (inv_pos.mpr (yp i))) (lo i)
    rw [pow_succ (2:ℕ) i,pow_mul]
    simpa only [one_div,inv_pow,inv_inv,y] using bound
  · calc
      _ ≤ ∏ i ∈ range r, 2 / y i := Finset.prod_le_prod (fun i _ ↦ Real.sqrt_nonneg _)
        (fun i _ ↦ by simpa [Real.sqrt_sq (show 0 ≤ 2*(y i)⁻¹ by positivity),div_eq_mul_inv] using
          Real.sqrt_le_sqrt (hi i))
      _ = 2^r / W^(2^r-1) := by
        rw [Finset.prod_div_distrib,Finset.prod_const,card_range,←geometric_shift_product W r]
  · calc
      _ ≤ ∏ i ∈ range r, 2 * y i := Finset.prod_le_prod (fun i _ ↦ by positivity)
        (fun i _ ↦ by
          have lower := Real.le_sqrt_of_sq_le (lo i)
          have cmp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (inv_pos.mpr (yp i)) lower
          simpa only [div_eq_mul_inv,inv_inv] using cmp)
      _ = 2^r * W^(2^r-1) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,card_range,←geometric_shift_product W r]

#print axioms choose_geometric_shifts
end Fleet687.ClassicalPairs
