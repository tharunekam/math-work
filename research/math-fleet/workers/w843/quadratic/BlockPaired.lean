import BlockSeventh
import BlockOrders
import BlockWindow

/-! Repeated truncation orders retain a sixteenth of the full sieve density. -/

namespace Fleet687.Bonferroni

open Finset Nat

def pairedOrder (j : ℕ) : ℕ := 2+j/2

theorem paired_factorial_decay (j : ℕ) :
    120*42^j ≤ (5+2*j).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    let s := 5+2*j
    have pair : 42 ≤ (s+2)*(s+1) := by
      have hs : 5 ≤ s := by dsimp [s]; omega
      exact Nat.mul_le_mul (by omega : 7 ≤ s+2) (by omega : 6 ≤ s+1)
    have next : 5+2*(j+1) = s+2 := by dsimp [s]; omega
    rw [next, pow_succ]
    calc
      _ = 42*(120*42^j) := by ring
      _ ≤ 42*s.factorial := Nat.mul_le_mul_left 42 ih
      _ ≤ ((s+2)*(s+1))*s.factorial := Nat.mul_le_mul_right _ pair
      _ = (s+2).factorial := by
        rw [Nat.factorial_succ (s+1), Nat.factorial_succ s]
        ring

private theorem relative_decay (j : ℕ) :
    7*(3/2 : ℝ)^(5+2*j)/((5+2*j).factorial : ℝ) ≤
      (567/1280)*(3/56 : ℝ)^j := by
  have factorial : (120 : ℝ)*42^j ≤ ((5+2*j).factorial : ℝ) := by
    exact_mod_cast paired_factorial_decay j
  have ratio : (((3/2 : ℝ)^2)^j)/(42 : ℝ)^j = (3/56 : ℝ)^j := by
    rw [← div_pow]
    norm_num
  calc
    _ ≤ (7*(3/2 : ℝ)^(5+2*j))/(120*(42 : ℝ)^j) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) factorial
    _ = (567/1280)*((((3/2 : ℝ)^2)^j)/(42 : ℝ)^j) := by
      rw [pow_add, pow_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [ratio]

/-- The paired factorial tail spends less than fifteen sixteenths of the density. -/
theorem paired_relative_budget (m : ℕ) (u l : ℕ → ℝ)
    (base : ∀ j ∈ range m, 1/7 ≤ u j)
    (gap : ∀ j ∈ range m, ((5+2*(j/2)).factorial : ℝ)*(u j-l j) ≤
      (3/2 : ℝ)^(5+2*(j/2))) :
    (∑ j ∈ range m, (u j-l j)/u j) ≤ 15/16 := by
  have each (j : ℕ) (hj : j ∈ range m) :
      (u j-l j)/u j ≤ (567/1280)*(3/56 : ℝ)^(j/2) := by
    let s := 5+2*(j/2)
    have pos : 0 < u j := lt_of_lt_of_le (by norm_num) (base j hj)
    have fp : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have numerator : u j-l j ≤ (3/2 : ℝ)^s/(s.factorial : ℝ) := by
      apply (le_div_iff₀ fp).mpr
      simpa only [s, mul_comm (u j-l j)] using gap j hj
    calc
      _ ≤ ((3/2 : ℝ)^s/(s.factorial : ℝ))/(1/7) :=
        (div_le_div_of_nonneg_right numerator pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (base j hj))
      _ = 7*(3/2 : ℝ)^s/(s.factorial : ℝ) := by ring
      _ ≤ _ := relative_decay (j/2)
  have doubled (n : ℕ) :
      (∑ j ∈ range (2*n), (3/56 : ℝ)^(j/2)) =
        2 * ∑ j ∈ range n, (3/56 : ℝ)^j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ,
        show (2*n)/2=n by omega, show (2*n+1)/2=n by omega, ih,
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
      (∑ j ∈ range m, (3/56 : ℝ)^(j/2)) ≤
        ∑ j ∈ range (2*m), (3/56 : ℝ)^(j/2) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => by positivity)
  calc
    _ ≤ ∑ j ∈ range m, (567/1280)*(3/56 : ℝ)^(j/2) := sum_le_sum each
    _ = (567/1280)*∑ j ∈ range m, (3/56 : ℝ)^(j/2) := (mul_sum ..).symm
    _ ≤ (567/1280)*∑ j ∈ range (2*m), (3/56 : ℝ)^(j/2) :=
      mul_le_mul_of_nonneg_left short_sum (by norm_num)
    _ = (567/1280)*(2*∑ j ∈ range m, (3/56 : ℝ)^j) := by rw [doubled]
    _ ≤ 15/16 := by
      have tail : 0 ≤ (3/56 : ℝ)^m := by positivity
      linarith only [series m, tail]

/-- The canonical prime partition satisfies the paired truncation estimates. -/
theorem paired_block_moments (x m : ℕ) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p : ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*pairedOrder j)) ∧
    (∑ j ∈ range m,
      (blockTrunc (Q j) v (2*pairedOrder j) -
        blockTrunc (Q j) v (2*pairedOrder j+1)) /
        blockTrunc (Q j) v (2*pairedOrder j) ≤ 15/16) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p : ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*pairedOrder j)
  let l := fun j => blockTrunc (Q j) v (2*pairedOrder j+1)
  have nonneg (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have small (j p : ℕ) (hp : p ∈ Q j) : v p ≤ 1 := by
    have natural : 1 ≤ p :=
      (by decide : 1 ≤ 2).trans (mem_scaleBlock.mp hp).1.two_le
    have low : (1 : ℝ) ≤ p := by exact_mod_cast natural
    simpa only [v, one_div_one, one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) low
  have base (j : ℕ) : 1/7 ≤ u j := by
    apply (scale_block_density x (m-1-j)).trans
    exact (block_trunc_envelopes (Q j) v
      (fun p hp => ⟨nonneg p, small j p hp⟩) (pairedOrder j)).2
  have gap (j : ℕ) :
      ((5+2*(j/2)).factorial : ℝ)*(u j-l j) ≤ (3/2 : ℝ)^(5+2*(j/2)) := by
    have rank : 5+2*(j/2) = 2*pairedOrder j+1 := by
      dsimp [pairedOrder]
      omega
    have moment := factorial_rankMass (Q j) v nonneg (5+2*(j/2))
    have power := pow_le_pow_left₀ (sum_nonneg fun p _ => nonneg p)
      (scale_block_mass x (m-1-j)) (5+2*(j/2))
    dsimp only [u, l]
    rw [block_trunc_gap, ← rank]
    exact moment.trans power
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j),
    paired_relative_budget m u l (fun j _ => base j) (fun j _ => gap j)⟩

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.paired_factorial_decay
#print axioms Fleet687.Bonferroni.paired_relative_budget
#print axioms Fleet687.Bonferroni.paired_block_moments
