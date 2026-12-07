import BlockCapped
import BlockFactorial

/-! A degree-thirty unconditional bound from factorial decay of omitted squarefree moments. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

def factorialBlockOrder (j : ℕ) := 3+j

theorem factorial_block_moments (x m : ℕ) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p : ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*factorialBlockOrder j)) ∧
    (∑ j ∈ range m, (blockTrunc (Q j) v (2*factorialBlockOrder j) - blockTrunc (Q j) v (2*factorialBlockOrder j+1)) /
      blockTrunc (Q j) v (2*factorialBlockOrder j) ≤ 3/4) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p : ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*factorialBlockOrder j)
  let l := fun j => blockTrunc (Q j) v (2*factorialBlockOrder j+1)
  have nonneg (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have block_mass (j : ℕ) : ∑ p ∈ Q j, v p ≤ 2 := by
    let a := 2^(m-1-j)
    have eval : Q j = (tail (2^a) (2^(2*a))).filter (fun p => p ≤ x) := by
      unfold Q reversedScaleBlock scaleBlock blockScale
      rw [pow_succ' 2 (m-1-j)]
    rw [eval]
    calc
      _ ≤ mass (2^a) (2^(2*a)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => nonneg p)
      _ ≤ 2 := doubling_shell_mass a (by dsimp [a]; positivity)
  have small (j p : ℕ) (hp : p ∈ Q j) : v p ≤ 1/3 := by
    have floor := (mem_scaleBlock.mp hp).2.1
    have start : 2 ≤ blockScale (m-1-j) := by
      change 2^1 ≤ (2 : ℕ)^(2^(m-1-j))
      have power_positive : 0 < (2 : ℕ)^(m-1-j) := by positivity
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have lo : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    simpa only [v,one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) lo
  have base (j : ℕ) : 1/27 ≤ u j := by
    apply (odd_block_density (Q j) v nonneg (small j) (block_mass j)).trans
    exact (block_trunc_envelopes (Q j) v
      (fun p hp => ⟨nonneg p,(small j p hp).trans (by norm_num)⟩) (factorialBlockOrder j)).2
  have gap (j : ℕ) : ((7+2*j).factorial : ℝ)*(u j-l j) ≤ 2^(7+2*j) := by
    have equal : 7+2*j = 2*factorialBlockOrder j+1 := by dsimp [factorialBlockOrder]; omega
    have moment := factorial_rankMass (Q j) v nonneg (7+2*j)
    have power := pow_le_pow_left₀ (sum_nonneg fun p _ => nonneg p) (block_mass j) (7+2*j)
    dsimp only [u,l]
    rw [block_trunc_gap, ← equal]
    exact moment.trans power
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j),
    factorial_relative_budget m u l (fun j _ => base j) (fun j _ => gap j)⟩

/-- The factorial-moment sieve excludes every completely covered interval
longer than 2^25 x^30 for the original canonical Jacobsthal quantity. -/
theorem Y_polynomial_30 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^25*x^30 := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have data := scale_setup x m factorialBlockOrder hx window.1
  let D := 2*(x^7*(blockScale m)^11)
  let H := 4*x*D+1
  have moments := factorial_block_moments x m
  have strict : Erdos687.Y x < H := by
    apply Y_lt_of_block_fraction (x := x) (H := H) (D := D) 4 (by decide) (by omega)
      2 m (reversedScaleBlock x m) factorialBlockOrder data.1 data.2
      (capped_order_moduli x m 3 hx (by dsimp [m]; omega) data.1) moments.1 _ (by dsimp [H]; omega)
    convert moments.2 using 1 <;> norm_num
  have endpoint_bound : Erdos687.Y x ≤ 4*x*(2*(x^7*(blockScale m)^11)) := Nat.le_of_lt_succ strict
  calc
    _ ≤ 4*x*(2*(x^7*(blockScale m)^11)) := endpoint_bound
    _ ≤ 4*x*(2*(x^7*((2*x)^2)^11)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left window.2 11)))
    _ = 2^25*x^30 := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_polynomial_30
