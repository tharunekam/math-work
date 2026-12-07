import BlockFifth
import BlockPaired

/-! Shift the initial truncation order to the three largest prime blocks. -/

namespace Fleet687.Bonferroni

open Finset Nat

def shiftedOrder (j : ℕ) : ℕ := 2+(j-1)/2

private theorem shifted_decay (j : ℕ) :
    5*(3/2 : ℝ)^(5+2*j)/((5+2*j).factorial : ℝ) ≤
      (81/256)*(3/56 : ℝ)^j := by
  have factorial : (120 : ℝ)*42^j ≤ ((5+2*j).factorial : ℝ) := by
    exact_mod_cast paired_factorial_decay j
  have ratio : (((3/2 : ℝ)^2)^j)/(42 : ℝ)^j = (3/56 : ℝ)^j := by
    rw [← div_pow]
    norm_num
  calc
    _ ≤ (5*(3/2 : ℝ)^(5+2*j))/(120*(42 : ℝ)^j) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) factorial
    _ = (81/256)*((((3/2 : ℝ)^2)^j)/(42 : ℝ)^j) := by
      rw [pow_add, pow_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [ratio]

/-- The paired factorial tail spends less than 127/128 of the density. -/
theorem shifted_relative_budget (m : ℕ) (u l : ℕ → ℝ)
    (base : ∀ j ∈ range m, 1/5 ≤ u j)
    (gap : ∀ j ∈ range m, ((5+2*((j-1)/2)).factorial : ℝ)*(u j-l j) ≤
      (3/2 : ℝ)^(5+2*((j-1)/2))) :
    (∑ j ∈ range m, (u j-l j)/u j) ≤ 127/128 := by
  have each (j : ℕ) (hj : j ∈ range m) :
      (u j-l j)/u j ≤ (81/256)*(3/56 : ℝ)^((j-1)/2) := by
    let s := 5+2*((j-1)/2)
    have pos : 0 < u j := lt_of_lt_of_le (by norm_num) (base j hj)
    have fp : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have numerator : u j-l j ≤ (3/2 : ℝ)^s/(s.factorial : ℝ) := by
      apply (le_div_iff₀ fp).mpr
      simpa only [s, mul_comm (u j-l j)] using gap j hj
    calc
      _ ≤ ((3/2 : ℝ)^s/(s.factorial : ℝ))/(1/5) :=
        (div_le_div_of_nonneg_right numerator pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (base j hj))
      _ = 5*(3/2 : ℝ)^s/(s.factorial : ℝ) := by ring
      _ ≤ _ := shifted_decay ((j-1)/2)
  have doubled (n : ℕ) :
      (∑ j ∈ range (2*n+1), (3/56 : ℝ)^((j-1)/2)) =
        1 + 2 * ∑ j ∈ range n, (3/56 : ℝ)^j := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ,
        show ((2*n+1)-1)/2=n by omega, show (((2*n+1)+1)-1)/2=n by omega, ih,
        sum_range_succ]
      ring
  have series (n : ℕ) :
      (∑ j ∈ range n, (3/56 : ℝ)^j) + (56/53)*(3/56 : ℝ)^n = 56/53 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih]
  have short_sum :
      (∑ j ∈ range m, (3/56 : ℝ)^((j-1)/2)) ≤
        ∑ j ∈ range (2*m+1), (3/56 : ℝ)^((j-1)/2) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => by positivity)
  calc
    _ ≤ ∑ j ∈ range m, (81/256)*(3/56 : ℝ)^((j-1)/2) := sum_le_sum each
    _ = (81/256)*∑ j ∈ range m, (3/56 : ℝ)^((j-1)/2) := (mul_sum ..).symm
    _ ≤ (81/256)*∑ j ∈ range (2*m+1), (3/56 : ℝ)^((j-1)/2) :=
      mul_le_mul_of_nonneg_left short_sum (by norm_num)
    _ = (81/256)*(1+2*∑ j ∈ range m, (3/56 : ℝ)^j) := by rw [doubled]
    _ ≤ 127/128 := by
      have tail : 0 ≤ (3/56 : ℝ)^m := by positivity
      linarith only [series m, tail]

/-- The canonical prime partition satisfies the paired truncation estimates. -/
theorem shifted_block_moments (x m : ℕ) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p : ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*shiftedOrder j)) ∧
    (∑ j ∈ range m,
      (blockTrunc (Q j) v (2*shiftedOrder j) -
        blockTrunc (Q j) v (2*shiftedOrder j+1)) /
        blockTrunc (Q j) v (2*shiftedOrder j) ≤ 127/128) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p : ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*shiftedOrder j)
  let l := fun j => blockTrunc (Q j) v (2*shiftedOrder j+1)
  have nonneg (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have small (j p : ℕ) (hp : p ∈ Q j) : v p ≤ 1 := by
    have natural : 1 ≤ p :=
      (by decide : 1 ≤ 2).trans (mem_scaleBlock.mp hp).1.two_le
    have low : (1 : ℝ) ≤ p := by exact_mod_cast natural
    simpa only [v, one_div_one, one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) low
  have base (j : ℕ) : 1/5 ≤ u j := by
    apply (scale_block_fifth x (m-1-j)).trans
    exact (block_trunc_envelopes (Q j) v
      (fun p hp => ⟨nonneg p, small j p hp⟩) (shiftedOrder j)).2
  have gap (j : ℕ) :
      ((5+2*((j-1)/2)).factorial : ℝ)*(u j-l j) ≤ (3/2 : ℝ)^(5+2*((j-1)/2)) := by
    have rank : 5+2*((j-1)/2) = 2*shiftedOrder j+1 := by
      dsimp [shiftedOrder]
      omega
    have moment := factorial_rankMass (Q j) v nonneg (5+2*((j-1)/2))
    have power := pow_le_pow_left₀ (sum_nonneg fun p _ => nonneg p)
      (scale_block_mass x (m-1-j)) (5+2*((j-1)/2))
    dsimp only [u, l]
    rw [block_trunc_gap, ← rank]
    exact moment.trans power
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j),
    shifted_relative_budget m u l (fun j _ => base j) (fun j _ => gap j)⟩

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.shifted_relative_budget
#print axioms Fleet687.Bonferroni.shifted_block_moments
