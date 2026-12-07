import BlockWindow
import BlockCanonical

/-! A smaller polynomial upper bound from the three-weight dyadic sieve. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

def shortOrder (j : ℕ) := 5+j

theorem short_order_moments (x m : ℕ) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p : ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*shortOrder j)) ∧
    (∑ j ∈ range m, (blockTrunc (Q j) v (2*shortOrder j) - blockTrunc (Q j) v (2*shortOrder j+1)) /
      blockTrunc (Q j) v (2*shortOrder j) ≤ 1/2) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p : ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*shortOrder j)
  let l := fun j => blockTrunc (Q j) v (2*shortOrder j+1)
  have intervals (j : ℕ) :
      Q j = (tail (2^(2^(m-1-j))) (2^(2*2^(m-1-j)))).filter (fun p => p ≤ x) := by
    unfold Q reversedScaleBlock scaleBlock blockScale
    rw [pow_succ' 2 (m-1-j)]
  have massBound (j : ℕ) : ∑ p ∈ Q j, v p ≤ 2 := by
    let a := 2^(m-1-j)
    rw [intervals]
    calc
      _ ≤ mass (2^a) (2^(2*a)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
      _ ≤ 2 := doubling_shell_mass a (by dsimp [a]; positivity)
  have base (j : ℕ) : 1/81 ≤ u j := by
    have close : 1/81 ≤ ∏ p ∈ Q j, (1-v p) := by
      rw [intervals]
      exact (dyadic_block_estimates x (2^(m-1-j)) (by positivity)).2.1
    apply close.trans
    apply (block_trunc_envelopes (Q j) v _ (shortOrder j)).2
    intro p hp
    have prime := (mem_scaleBlock.mp hp).1
    have lo : (1 : ℝ) ≤ p := by exact_mod_cast prime.pos
    exact ⟨by positivity, by simpa only [v, one_div, inv_one] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) lo⟩
  have gap (j : ℕ) : (3 : ℝ)^(11+2*j)*(u j-l j) ≤ 729 := by
    dsimp only [u, l]
    rw [block_trunc_gap, show 11+2*j = 2*shortOrder j+1 by dsimp [shortOrder]; omega]
    exact triple_tilt (Q j) v (fun p => inv_nonneg.mpr (Nat.cast_nonneg p)) (massBound j) _
  have total := smaller_block_budget m u l (fun j _ => base j) (fun j _ => gap j)
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j), total.trans (by norm_num)⟩

/-- All residue assignments for primes up to x leave an uncovered integer
before a universal polynomial of degree 53. -/
theorem Y_polynomial_53 (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^54*x^53 := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have data := scale_setup x m shortOrder hx window.1
  let D := 2*(blockScale m)^26
  let H := 2*x*D+1
  have moments := short_order_moments x m
  have strict : Erdos687.Y x < H := Y_lt_of_accumulated (x := x) (H := H) (D := D) (by omega)
    2 m (reversedScaleBlock x m) shortOrder data.1 data.2 (order_moduli x m 5 data.1)
      moments.1 moments.2 (by dsimp [H]; omega)
  have endpoint_bound : Erdos687.Y x ≤ 2*x*(2*(blockScale m)^26) := Nat.le_of_lt_succ strict
  calc
    _ ≤ 2*x*(2*(blockScale m)^26) := endpoint_bound
    _ ≤ 2*x*(2*((2*x)^2)^26) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left window.2 26))
    _ = 2^54*x^53 := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.short_order_moments
#print axioms Fleet687.Bonferroni.Y_polynomial_53
