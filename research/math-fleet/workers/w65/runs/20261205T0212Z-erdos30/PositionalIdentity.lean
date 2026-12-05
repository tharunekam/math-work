import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The positional variance of a finite, ordered real ruler at periodic slope.
The identity is algebraic, so monotonicity and the Sidon condition are unnecessary. -/

open scoped BigOperators

namespace W65.PositionalIdentity

private theorem sum_ranks (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * (k - 1 : ℝ) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_rank_squares (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)^2) =
      (k : ℝ) * (k - 1 : ℝ) * (2*k - 1 : ℝ) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem pair_linear (k : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, (a j - a i)) =
      2 * (∑ i ∈ Finset.range k, (i : ℝ) * a i) -
        (k - 1 : ℝ) * ∑ i ∈ Finset.range k, a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    ring

private theorem pair_square (k : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, (a j - a i)^2) =
      (k : ℝ) * (∑ i ∈ Finset.range k, (a i)^2) - (∑ i ∈ Finset.range k, a i)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinner : (∑ i ∈ Finset.range k, (a k - a i)^2) =
        (k : ℝ) * (a k)^2 - (2 * a k) * (∑ i ∈ Finset.range k, a i) +
          ∑ i ∈ Finset.range k, (a i)^2 := by
      simp_rw [show ∀ i, (a k - a i)^2 = (a k)^2 - (2*a k)*a i + (a i)^2 by
        intro i; ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_range_succ, ih, hinner]
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    ring

private theorem prefix_identity (k : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    12 * ((k : ℝ) * (∑ i ∈ Finset.range k, (a i - s*(i : ℝ))^2) -
      (∑ i ∈ Finset.range k, (a i - s*(i : ℝ)))^2) =
    ((k : ℝ)*s)^2 * ((k : ℝ)^2-1) -
      12 * ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j,
        (a j-a i) * ((k : ℝ)*s-(a j-a i)) := by
  have hsq : (∑ i ∈ Finset.range k, (a i - s*(i : ℝ))^2) =
      (∑ i ∈ Finset.range k, (a i)^2) -
      (2*s)*(∑ i ∈ Finset.range k, (i : ℝ)*a i) +
      s^2*(∑ i ∈ Finset.range k, (i : ℝ)^2) := by
    simp_rw [show ∀ i, (a i - s*(i : ℝ))^2 =
      (a i)^2-(2*s)*((i : ℝ)*a i)+s^2*(i : ℝ)^2 by intro i; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpot : (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j,
      (a j-a i)*((k : ℝ)*s-(a j-a i))) =
      ((k : ℝ)*s)*(∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, (a j-a i)) -
      (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, (a j-a i)^2) := by
    simp_rw [show ∀ j i, (a j-a i)*((k : ℝ)*s-(a j-a i)) =
      ((k : ℝ)*s)*(a j-a i)-(a j-a i)^2 by intro j i; ring]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, hpot, pair_linear, pair_square, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ranks, sum_rank_squares]
  ring

/-- Sum of D(M−D) over mark pairs, with D the signed displacement from the
earlier to the later mark. For increasing marks the displacements are positive. -/
def pairPotential {k : ℕ} (a : Fin k → ℝ) (M : ℝ) : ℝ :=
  ∑ j : Fin k, ∑ i : Fin j.val,
    let d := a j - a ⟨i.val, lt_trans i.isLt j.isLt⟩
    d * (M - d)

/-- Twelve times the residual scatter equals the grid's contribution minus
twelve times the circular pair potential at period K·s. The scatter is K²
times the population variance of the residuals aᵢ−si. -/
theorem positional_identity {k : ℕ} (a : Fin k → ℝ) (s : ℝ) :
    12 * ((k : ℝ) * (∑ i : Fin k, (a i-s*(i.val : ℝ))^2) -
      (∑ i : Fin k, (a i-s*(i.val : ℝ)))^2) =
      ((k : ℝ)*s)^2 * ((k : ℝ)^2-1) - 12 * pairPotential a ((k : ℝ)*s) := by
  let g (i : ℕ) : ℝ := if hi : i < k then a ⟨i, hi⟩ else 0
  have hg (i : Fin k) : g i.val = a i := by simp [g, i.isLt]
  have hpot : (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j,
        (g j-g i)*((k : ℝ)*s-(g j-g i))) = pairPotential a ((k : ℝ)*s) := by
    unfold pairPotential
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val < k := lt_trans i.isLt j.isLt
    simp [g, hi, j.isLt]
  have h := prefix_identity k g s
  rw [hpot] at h
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [hg] using h

/-- At periodic slope M/K, knowledge of the circular pair distances determines
the positional residual variance exactly, for every nonempty ruler. -/
theorem periodic_positional_identity {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (M : ℝ) :
    12 * ((k : ℝ) * (∑ i : Fin k, (a i-(M/k)*(i.val : ℝ))^2) -
      (∑ i : Fin k, (a i-(M/k)*(i.val : ℝ)))^2) =
      M^2 * ((k : ℝ)^2-1) - 12 * pairPotential a M := by
  have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hs : (k : ℝ) * (M/k) = M := by field_simp
  simpa only [hs] using positional_identity a (M/k)

#print axioms positional_identity
#print axioms periodic_positional_identity

end W65.PositionalIdentity
