import Density

/-! Bound the full sieve density at the one-hundred-twenty-eighth power. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

private theorem dense_window_allowance (k : ℕ) (large : 14≤k) :
    128*(1+7*(k+1))+1 ≤ (2:ℕ)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 14+(j+1)=(14+j)+1 by omega, pow_succ]
    omega

/-- An explicit lower bound for the prime product raised to its 128th power. -/
theorem full_density_one_twenty_eighth (x : ℕ) (large : 16384 ≤ x.log2) :
    1 ≤ (x:ℝ)*(fullPrimeDensity x)^128 := by
  let A := x.log2+1
  let k := A.log2
  let m := k+1
  have hx : 2≤x := by
    by_contra! h
    interval_cases x
    · exact (by decide : ¬16384 ≤ Nat.log2 0) large
    · exact (by decide : ¬16384 ≤ Nat.log2 1) large
  have cover := (canonical_block_window x hx).1
  have estimate := density_by_number_of_blocks x m hx
  rw [min_eq_left cover] at estimate
  have loga : 14≤k := by
    by_contra! small
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k] at small; omega : A.log2+1≤14)
    have h := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=A)) bound
    have t : 16384≤A := by dsimp [A]; omega
    have v : (2:ℕ)^14=16384 := by decide
    omega
  have capacity := dense_window_allowance k loga
  have ksmall : 2^k≤A := Nat.log2_self_le (by dsimp [A]; omega)
  have enough : 128*(1+7*m)+1 ≤ A := capacity.trans ksmall
  have height : 128*(1+7*m)≤x.log2 := by dsimp [A] at enough; omega
  have expbound : (2:ℕ)^(128*(1+7*m)) ≤ x :=
    (Nat.pow_le_pow_right (by decide) height).trans (Nat.log2_self_le (by omega))
  have same : ((2:ℝ)*128^m)^128 = (2:ℝ)^(128*(1+7*m)) := by
    calc
      _ = ((2:ℝ)^(1+7*m))^128 := by
        congr 1
        rw [pow_add, pow_one, pow_mul]
        norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have cap : ((2:ℝ)*128^m)^128 ≤ x := by rw [same]; exact_mod_cast expbound
  have powBound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) estimate 128
  rw [one_pow, mul_pow] at powBound
  exact powBound.trans (mul_le_mul_of_nonneg_right cap (pow_nonneg (full_density_nonneg _) _))

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.full_density_one_twenty_eighth
