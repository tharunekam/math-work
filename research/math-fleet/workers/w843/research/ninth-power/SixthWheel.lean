import NinthArithmetic

/-! The comparison product over both invertible classes modulo six. -/

namespace Fleet687.Bonferroni

open Finset

def sixthPair (j : ℕ) : ℝ :=
  ((6*(j:ℝ)+4)/(6*j+5))*((6*j+6)/(6*j+7))

theorem sixth_pairs_cube (k : ℕ) :
    (1:ℝ)/(6*k+1) ≤ (∏ j ∈ range k, sixthPair j)^3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ, mul_pow]
    have atPair := sixth_wheel_pair (6*(k:ℝ)) (by positivity)
    have denomin : 0 < 6*(k:ℝ)+1 := by positivity
    have endpoint : 0 < 6*(k:ℝ)+7 := by positivity
    calc
      _ = (1/(6*(k:ℝ)+1))*((6*k+1)/(6*k+7)) := by
        push_cast
        field_simp [denomin.ne',endpoint.ne'] <;> ring
      _ ≤ _ := mul_le_mul ih atPair (by positivity)
        (pow_nonneg (prod_nonneg fun j _ => by unfold sixthPair; positivity) 3)

private def oddWheelWeight (n : ℕ) : ℝ :=
  if 3 < n ∧ n.Prime then 1-(n:ℝ)⁻¹ else 1

private theorem oddWeight_nonneg (n : ℕ) : 0 ≤ oddWheelWeight n := by
  unfold oddWheelWeight
  split_ifs with small
  · have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    apply sub_nonneg.mpr
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) one
  · norm_num

private theorem oddWeight_lower {n : ℕ} (hn : 0 < n) :
    1-(n:ℝ)⁻¹ ≤ oddWheelWeight n := by
  unfold oddWheelWeight
  split_ifs <;> first | exact le_rfl | exact sub_le_self _ (by positivity)

private theorem oddWeight_clear {n d : ℕ} (divisor : d ∣ n) (small : d=2 ∨ d=3) :
    oddWheelWeight n = 1 := by
  unfold oddWheelWeight
  apply if_neg
  rintro ⟨large,prime⟩
  obtain one | self := (Nat.dvd_prime prime).mp divisor <;> omega

theorem sixth_pairs_le_odd_weights (k : ℕ) :
    (∏ j ∈ range k, sixthPair j) ≤ ∏ n ∈ range (6*k+2), oddWheelWeight n := by
  induction k with
  | zero => norm_num [prod_range_succ, oddWheelWeight]
  | succ k ih =>
    have two := oddWeight_clear (n := 6*k+2) (d := 2) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inl rfl)
    have three := oddWeight_clear (n := 6*k+3) (d := 3) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inr rfl)
    have four := oddWeight_clear (n := 6*k+4) (d := 2) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inl rfl)
    have six := oddWeight_clear (n := 6*k+6) (d := 2) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inl rfl)
    have ratio (n : ℕ) (hn : 0 < n) : ((n:ℝ)-1)/n ≤ oddWheelWeight n := by
      have nonzero : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      convert oddWeight_lower hn using 1
      field_simp [nonzero]
    have paired : sixthPair k ≤ oddWheelWeight (6*k+5)*oddWheelWeight (6*k+7) := by
      have fifth := ratio (6*k+5) (by omega)
      have seventh := ratio (6*k+7) (by omega)
      push_cast at fifth seventh
      unfold sixthPair
      apply mul_le_mul _ _ (by positivity) (oddWeight_nonneg _)
      · convert fifth using 1 <;> ring
      · convert seventh using 1 <;> ring
    rw [prod_range_succ]
    calc
      _ ≤ (∏ n ∈ range (6*k+2), oddWheelWeight n) *
            (oddWheelWeight (6*k+5)*oddWheelWeight (6*k+7)) :=
        mul_le_mul ih paired (by unfold sixthPair; positivity) (prod_nonneg fun n _ => oddWeight_nonneg n)
      _ = _ := by
        rw [show 6*(k+1)+2=(6*k+2)+1+1+1+1+1+1 by omega]
        conv_rhs =>
          rw [prod_range_succ, prod_range_succ, prod_range_succ,
            prod_range_succ, prod_range_succ, prod_range_succ]
        change _ = ((((((∏ n ∈ range (6*k+2), oddWheelWeight n) * oddWheelWeight (6*k+2)) *
          oddWheelWeight (6*k+3)) * oddWheelWeight (6*k+4)) * oddWheelWeight (6*k+5)) *
          oddWheelWeight (6*k+6)) * oddWheelWeight (6*k+7)
        rw [two,three,four,six]
        ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_pairs_cube
#print axioms Fleet687.Bonferroni.sixth_pairs_le_odd_weights
