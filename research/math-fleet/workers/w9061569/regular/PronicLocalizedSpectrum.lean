import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Compression by nonnegative vectors preserves entrywise nonnegativity. -/
theorem localized_compression_entry
    {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (u v : ι → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    0 ≤ ∑ i, ∑ j, u i * M i j * v j := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hu i) (hM i j)) (hv j)

/-- Every odd closed-walk moment of a nonnegative matrix is nonnegative;
the finite multiplication induction does not require symmetry. -/
theorem localized_nonnegative_power
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M^k) i j := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

theorem localized_nonnegative_walk_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    0 ≤ ∑ i, (M^k) i i :=
  Finset.sum_nonneg fun i _ => localized_nonnegative_power M hM k i i

/-- Trace, spectral-radius dominance and cubic trace are distinct tests. -/
theorem localized_cubic_strict_example :
    (0 : ℝ) < 1 + 1/2 + 1/2 - 9/10 - 9/10 ∧
    (1 : ℝ) ≥ 9/10 ∧
    (1 : ℝ)^3 + (1/2)^3 + (1/2)^3 - (9/10)^3 - (9/10)^3 < 0 := by
  norm_num

/-- Distinct points of the common quarter lattice have squared distance at
least two when their squared norms lie in the same even-spaced lattice. -/
theorem localized_lattice_separation
    (a b c distance : ℝ) (u v w : ℤ)
    (ha : a = (u : ℝ) - 1/4) (hb : b = (v : ℝ) - 1/4)
    (hc : c = (w : ℝ) - 1/4)
    (hpar : ∃ z : ℤ, u + v = 2*z)
    (hd : distance = a + b - 2*c) (hpos : 0 < distance) :
    2 ≤ distance := by
  obtain ⟨z, hz⟩ := hpar
  have hzR : (u : ℝ) + (v : ℝ) = 2*(z : ℝ) := by exact_mod_cast hz
  have he : distance = 2*((z : ℝ)-(w : ℝ)) := by linarith
  have hzw : (w : ℝ) < (z : ℝ) := by linarith
  have hzwZ : w < z := by exact_mod_cast hzw
  have hstep : w+1 ≤ z := by omega
  have hstepR : (w : ℝ)+1 ≤ (z : ℝ) := by exact_mod_cast hstep
  linarith

/-- Nonnegative row mass bounds every atom by its diagonal contribution. -/
theorem localized_atom_mass (p L beta : ℝ)
    (hL : 0 ≤ L) (hb : 0 < beta)
    (h : p * (L+beta) ≤ beta) : p ≤ beta/(L+beta) := by
  apply (le_div_iff₀ (show 0 < L+beta by linarith)).2
  exact h

/-- The norm lattice has spacing eight in the shift-three family. -/
theorem localized_high_radius_mass (p L r : ℝ)
    (h : (1-p)*L+p*(L+8) ≤ r/4) :
    p ≤ (r-4*L)/32 := by nlinarith

/-- Exact next-rank weight ledger: 21 singleton classes and 4 paired
classes at shift three, residue zero. -/
theorem localized_next_rank_weights :
    (21 : ℚ)/28+8/32=1 ∧ (7 : ℚ)/28=1/4 ∧
    (7 : ℚ)/32+1/32=1/4 ∧
    (7 : ℚ)/32-1/32=3/16 := by norm_num

end Erdos552

#print axioms Erdos552.localized_compression_entry
#print axioms Erdos552.localized_nonnegative_power
#print axioms Erdos552.localized_nonnegative_walk_trace
#print axioms Erdos552.localized_cubic_strict_example
#print axioms Erdos552.localized_lattice_separation
#print axioms Erdos552.localized_atom_mass
#print axioms Erdos552.localized_high_radius_mass
#print axioms Erdos552.localized_next_rank_weights
