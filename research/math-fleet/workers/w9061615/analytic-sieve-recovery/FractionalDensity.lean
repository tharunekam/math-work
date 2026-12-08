import Density

/-! Obtain a thirty-second-power lower bound for the full product density. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

private theorem fractional_block_allowance (k : ℕ) (large : 12≤k) :
    32*(1+7*(k+1))+1 ≤ (2:ℕ)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 12+(j+1)=(12+j)+1 by omega, pow_succ]
    omega

/-- Beyond an explicit cutoff, the density loses at most one thirty-second of a power. -/
theorem full_density_thirtysecond (x : ℕ) (large : 2^4096 ≤ x) :
    1 ≤ (x:ℝ)*(fullPrimeDensity x)^32 := by
  let A := x.log2+1
  let k := A.log2
  let m := k+1
  have hx : 2 ≤ x := by
    calc 2 = (2 : ℕ) ^ 1 := (pow_one _).symm
         _ ≤ 2 ^ 4096 := Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 4096)
         _ ≤ x := large
  have cover := (canonical_block_window x hx).1
  have estimate := density_by_number_of_blocks x m hx
  rw [min_eq_left cover] at estimate
  have logx : 4096≤x.log2 := by
    by_contra! small
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : x.log2+1≤4096)
    exact (not_lt_of_ge large) (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=x)) bound)
  have loga : 12≤k := by
    by_contra! small
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k] at small; omega : A.log2+1≤12)
    have h := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=A)) bound
    have t : 4096≤A := by dsimp [A]; omega
    have v : (2:ℕ)^12=4096 := by decide
    omega
  have capacity := fractional_block_allowance k loga
  have ksmall : 2^k≤A := Nat.log2_self_le (by dsimp [A]; omega)
  have enough : 32*(1+7*m)+1 ≤ A := capacity.trans ksmall
  have height : 32*(1+7*m)≤x.log2 := by dsimp [A] at enough; omega
  have expbound : (2:ℕ)^(32*(1+7*m)) ≤ x :=
    (Nat.pow_le_pow_right (by decide) height).trans (Nat.log2_self_le (by omega))
  have same : ((2:ℝ)*128^m)^32 = (2:ℝ)^(32*(1+7*m)) := by
    calc
      _ = ((2:ℝ)^(1+7*m))^32 := by
        congr 1
        rw [pow_add, pow_one, pow_mul]
        norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have cap : ((2:ℝ)*128^m)^32 ≤ x := by rw [same]; exact_mod_cast expbound
  have powBound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) estimate 32
  rw [one_pow, mul_pow] at powBound
  exact powBound.trans (mul_le_mul_of_nonneg_right cap (pow_nonneg (full_density_nonneg _) _))

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.full_density_thirtysecond
