import SquareWheel
import BlockPartition

/-! An explicit sixteenth-power lower bound for the canonical prime sieve density. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

private theorem density_scale_step (x n : ℕ) :
    fullPrimeDensity (min x (blockScale (n+1))) =
      fullPrimeDensity (min x (blockScale n)) * ∏ p ∈ scaleBlock x n, (1-(p:ℝ)⁻¹) := by
  have order : blockScale n ≤ blockScale (n+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have partition : primesLE (min x (blockScale (n+1))) =
      primesLE (min x (blockScale n)) ∪ scaleBlock x n := by
    ext p
    by_cases prime : p.Prime
    · simp only [mem_primesLE, mem_union, mem_scaleBlock, le_min_iff, prime, and_true, true_and]
      omega
    · simp [mem_primesLE, mem_scaleBlock, prime]
  have disjoint : Disjoint (primesLE (min x (blockScale n))) (scaleBlock x n) := by
    apply disjoint_left.mpr
    intro p old new
    exact (not_lt_of_ge ((mem_primesLE.mp old).1.trans (min_le_right _ _))) (mem_scaleBlock.mp new).2.1
  unfold fullPrimeDensity
  rw [partition, prod_union disjoint]

private theorem positive_scale_factor (x n : ℕ) :
    1 ≤ 128 * ∏ p ∈ scaleBlock x n, (1-(p:ℝ)⁻¹) := by
  have bound := (dyadic_block_estimates x (2^n) (by positivity)).2.1
  have upper : blockScale (n+1) = 2^(2*(2^n)) := by
    unfold blockScale
    rw [pow_succ (2:ℕ) n, Nat.mul_comm (2^n) 2]
  have agree : scaleBlock x n = (tail (2^(2^n)) (2^(2*(2^n)))).filter (fun p => p≤x) := by
    unfold scaleBlock
    rw [upper]
    rfl
  rw [agree]
  linarith only [bound]

theorem density_by_number_of_blocks (x m : ℕ) (hx : 2 ≤ x) :
    1 ≤ 2*(128:ℝ)^m*fullPrimeDensity (min x (blockScale m)) := by
  induction m with
  | zero =>
    have cut : min x (blockScale 0) = 2 := min_eq_right hx
    have primes : primesLE 2 = {2} := by decide
    norm_num [cut, fullPrimeDensity, primes]
  | succ m ih =>
    have factor := positive_scale_factor x m
    calc
      (1:ℝ) = 1*1 := by norm_num
      _ ≤ (2*128^m*fullPrimeDensity (min x (blockScale m))) *
          (128*∏ p ∈ scaleBlock x m, (1-(p:ℝ)⁻¹)) :=
        mul_le_mul ih factor (by norm_num) (zero_le_one.trans ih)
      _ = _ := by rw [density_scale_step, pow_succ]; ring

private theorem block_count_allowance (k : ℕ) (large : 11≤k) :
    16*(1+7*(k+1))+1 ≤ (2:ℕ)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 11+(j+1)=(11+j)+1 by omega, pow_succ]
    omega

/-- Beyond an explicit cutoff, the density loses at most one sixteenth of a power. -/
theorem full_density_sixteenth (x : ℕ) (large : 2^2048 ≤ x) :
    1 ≤ (x:ℝ)*(fullPrimeDensity x)^16 := by
  let A := x.log2+1
  let k := A.log2
  let m := k+1
  have hx : 2 ≤ x := by
    calc 2 = (2 : ℕ) ^ 1 := (pow_one _).symm
         _ ≤ 2 ^ 2048 := Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 2048)
         _ ≤ x := large
  have cover := (canonical_block_window x hx).1
  have estimate := density_by_number_of_blocks x m hx
  rw [min_eq_left cover] at estimate
  have logx : 2048≤x.log2 := by
    by_contra! small
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : x.log2+1≤2048)
    exact (not_lt_of_ge large) (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=x)) bound)
  have loga : 11≤k := by
    by_contra! small
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k] at small; omega : A.log2+1≤11)
    have h := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=A)) bound
    have t : 2048≤A := by dsimp [A]; omega
    have v : (2:ℕ)^11=2048 := by decide
    omega
  have capacity := block_count_allowance k loga
  have ksmall : 2^k≤A := Nat.log2_self_le (by dsimp [A]; omega)
  have enough : 16*(1+7*m)+1 ≤ A := capacity.trans ksmall
  have height : 16*(1+7*m)≤x.log2 := by dsimp [A] at enough; omega
  have expbound : (2:ℕ)^(16*(1+7*m)) ≤ x :=
    (Nat.pow_le_pow_right (by decide) height).trans (Nat.log2_self_le (by omega))
  have same : ((2:ℝ)*128^m)^16 = (2:ℝ)^(16*(1+7*m)) := by
    calc
      _ = ((2:ℝ)^(1+7*m))^16 := by
        congr 1
        rw [pow_add, pow_one, pow_mul]
        norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have cap : ((2:ℝ)*128^m)^16 ≤ x := by rw [same]; exact_mod_cast expbound
  have powBound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) estimate 16
  rw [one_pow, mul_pow] at powBound
  exact powBound.trans (mul_le_mul_of_nonneg_right cap (pow_nonneg (full_density_nonneg _) _))

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.density_by_number_of_blocks
#print axioms Fleet687.Bonferroni.full_density_sixteenth
