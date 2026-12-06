import BlockWindow
import BlockCanonical

/-! Polynomial control of the canonical Jacobsthal covering length at every cutoff. -/

namespace Fleet687.Bonferroni

open Finset Nat

private def order (j : ℕ) := 7+j

private theorem scale_moments (x m : ℕ) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p : ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*order j)) ∧
    (∑ j ∈ range m, (blockTrunc (Q j) v (2*order j) - blockTrunc (Q j) v (2*order j+1)) /
      blockTrunc (Q j) v (2*order j) ≤ 1/2) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p : ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*order j)
  let l := fun j => blockTrunc (Q j) v (2*order j+1)
  have using_block (j : ℕ) :
      (1/81 : ℝ) ≤ ∏ p ∈ Q j, (1-v p) ∧ ∀ s : ℕ,
      (2 : ℝ)^s*(∑ T ∈ (Q j).powersetCard s, ∏ p ∈ T, v p) ≤ 81 := by
    let a := 2^(m-1-j)
    have old := (dyadic_block_estimates x a (by dsimp [a]; positivity)).2
    simpa only [Q, reversedScaleBlock, scaleBlock, blockScale, v, a, pow_succ' 2 (m-1-j)] using old
  have base (j : ℕ) : 1/81 ≤ u j := by
    apply (using_block j).1.trans
    apply (block_trunc_envelopes (Q j) v _ (order j)).2
    intro p hp
    have prime := (mem_scaleBlock.mp hp).1
    have lo : (1 : ℝ) ≤ p := by exact_mod_cast prime.pos
    exact ⟨by positivity, by simpa only [v, one_div, inv_one] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) lo⟩
  have gap (j : ℕ) : (2 : ℝ)^(15+2*j)*(u j-l j) ≤ 81 := by
    dsimp only [u, l]
    rw [block_trunc_gap, show 15+2*j = 2*order j+1 by dsimp [order]; omega]
    exact (using_block j).2 _
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j),
    geometric_error_budget m u l (fun j _ => base j) (fun j _ => gap j)⟩

/-- An unconditional polynomial upper bound for the original canonical quantity,
uniform over the prescribed prime residues. -/
theorem Y_polynomial (x : ℕ) (hx : 2 ≤ x) : Erdos687.Y x ≤ 2^70*x^69 := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have data := scale_setup x m order hx window.1
  let D := 2*(blockScale m)^34
  let H := 2*x*D+1
  have moments := scale_moments x m
  have strict : Erdos687.Y x < H := Y_lt_of_accumulated (x := x) (H := H) (D := D) (by omega)
    2 m (reversedScaleBlock x m) order data.1 data.2 (order_moduli x m 7 data.1) moments.1 moments.2 (by dsimp [H]; omega)
  have endpoint_bound : Erdos687.Y x ≤ 2*x*(2*(blockScale m)^34) := Nat.le_of_lt_succ strict
  calc
    _ ≤ 2*x*(2*(blockScale m)^34) := endpoint_bound
    _ ≤ 2*x*(2*((2*x)^2)^34) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left window.2 34))
    _ = 2^70*x^69 := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_polynomial
