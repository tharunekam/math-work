import Mathlib
import PlanarGram

namespace Erdos132.FourPointNonacute

open Erdos132.PlanarGram

private theorem determinant_positive {a b c d e f : ℝ}
    (first_positive : e < a) (second_positive : f < b)
    (third_positive : e + f < c + d) (base_nonnegative : 0 ≤ d)
    (left_nonnegative : d ≤ e) (right_nonnegative : d ≤ f) :
    0 < a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2 := by
  let first := a-e
  let second := b-f
  let third := c-e-f+d
  let left := e-d
  let right := f-d
  have first_pos : 0 < first := by dsimp [first]; linarith
  have second_pos : 0 < second := by dsimp [second]; linarith
  have third_pos : 0 < third := by dsimp [third]; linarith
  have left_nonneg : 0 ≤ left := by dsimp [left]; linarith
  have right_nonneg : 0 ≤ right := by dsimp [right]; linarith
  have identity :
      a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2 =
        first*second*third +
        first*second*(d+left+right) +
        first*third*(d+right) +
        second*third*(d+left) +
        first*left*(d+right) +
        second*right*(d+left) +
        third*(d*left+d*right+left*right) +
        d*left*right := by
    dsimp [first, second, third, left, right]
    ring
  rw [identity]
  positivity

private theorem determinant_positive_of_acute {a b c d e f : ℝ}
    (d_positive : 0 < d) (e_positive : 0 < e) (f_positive : 0 < f)
    (d_lt_a : d < a) (e_lt_a : e < a)
    (d_lt_b : d < b) (f_lt_b : f < b)
    (e_lt_c : e < c) (f_lt_c : f < c)
    (at_first : d+e < a+f) (at_second : d+f < b+e)
    (at_third : e+f < c+d) :
    0 < a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2 := by
  rcases le_total d e with d_le_e | e_le_d
  · rcases le_total d f with d_le_f | f_le_d
    · exact determinant_positive e_lt_a f_lt_b at_third
        d_positive.le d_le_e d_le_f
    · have result := determinant_positive d_lt_b e_lt_c at_first
        f_positive.le f_le_d (f_le_d.trans d_le_e)
      nlinarith only [result]
  · rcases le_total e f with e_le_f | f_le_e
    · have result := determinant_positive d_lt_a f_lt_c at_second
        e_positive.le e_le_d e_le_f
      nlinarith only [result]
    · have result := determinant_positive d_lt_b e_lt_c at_first
        f_positive.le (f_le_e.trans e_le_d) f_le_e
      nlinarith only [result]

/-- Among four planar sites, some triangle has a nonacute angle.
The indices are distinct even when the sites coincide. -/
theorem nonacute_triangle (p : Fin 4 → Plane) :
    ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      sqDist (p i) (p j) + sqDist (p i) (p k) ≤ sqDist (p j) (p k) := by
  by_contra contrary
  have acute (i j k : Fin 4) (first : i ≠ j) (second : i ≠ k) (third : j ≠ k) :
      sqDist (p j) (p k) < sqDist (p i) (p j) + sqDist (p i) (p k) :=
    lt_of_not_ge (fun comparison => contrary ⟨i, j, k, first, second, third, comparison⟩)
  have h012 := acute 0 1 2 (by decide) (by decide) (by decide)
  have h102 := acute 1 0 2 (by decide) (by decide) (by decide)
  have h201 := acute 2 0 1 (by decide) (by decide) (by decide)
  have h013 := acute 0 1 3 (by decide) (by decide) (by decide)
  have h103 := acute 1 0 3 (by decide) (by decide) (by decide)
  have h301 := acute 3 0 1 (by decide) (by decide) (by decide)
  have h023 := acute 0 2 3 (by decide) (by decide) (by decide)
  have h203 := acute 2 0 3 (by decide) (by decide) (by decide)
  have h302 := acute 3 0 2 (by decide) (by decide) (by decide)
  have h123 := acute 1 2 3 (by decide) (by decide) (by decide)
  have h213 := acute 2 1 3 (by decide) (by decide) (by decide)
  have h312 := acute 3 1 2 (by decide) (by decide) (by decide)
  simp only [sqDist, dist_comm] at h012 h102 h201 h013 h103 h301
    h023 h203 h302 h123 h213 h312
  have positive :
      0 < gramPolynomial (sqDist (p 0) (p 1)) (sqDist (p 0) (p 2))
        (sqDist (p 0) (p 3)) (sqDist (p 1) (p 2))
        (sqDist (p 1) (p 3)) (sqDist (p 2) (p 3)) := by
    dsimp only [gramPolynomial]
    apply determinant_positive_of_acute
    all_goals
      simp only [sqDist, dist_comm]
      linarith only [h012, h102, h201, h013, h103, h301,
        h023, h203, h302, h123, h213, h312]
  have zero := gram_eq_zero (p 0) (p 1) (p 2) (p 3)
  linarith only [positive, zero]


/-- One vertex of four sites has total squared spoke length at most twice
the common squared-diameter bound. -/
theorem four_point_spoke_sum (p : Fin 4 → Plane) (bound : ℝ)
    (bounded : ∀ i j, sqDist (p i) (p j) ≤ bound) :
    ∃ i, (∑ j, sqDist (p i) (p j)) ≤ 2*bound := by
  classical
  obtain ⟨i, j, k, first, second, third, nonacute⟩ := nonacute_triangle p
  let remainder : Finset (Fin 4) := Finset.univ \ {i, j, k}
  have remainder_card : remainder.card = 1 := by
    dsimp [remainder]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [first, second, third]
  have remainder_bound : (∑ q ∈ remainder, sqDist (p i) (p q)) ≤ bound := by
    calc
      (∑ q ∈ remainder, sqDist (p i) (p q)) ≤ ∑ q ∈ remainder, bound :=
        Finset.sum_le_sum (fun q _ => bounded i q)
      _ = bound := by simp [remainder_card]
  have split :
      (∑ q ∈ remainder, sqDist (p i) (p q)) +
        sqDist (p i) (p j) + sqDist (p i) (p k) =
        ∑ q, sqDist (p i) (p q) := by
    simpa [remainder, first, second, third, sqDist, add_assoc] using
      Finset.sum_sdiff (f := fun q => sqDist (p i) (p q))
        (Finset.subset_univ ({i, j, k} : Finset (Fin 4)))
  refine ⟨i, ?_⟩
  have opposite_bound := bounded j k
  linarith only [remainder_bound, nonacute, opposite_bound, split]

/-- If the triple at indices1,2,3 maximizes its internal squared-distance sum
against all three replacements by index0, its outside spoke sum is bounded. -/
theorem maximal_triple_spoke_sum (p : Fin 4 → Plane) (bound : ℝ)
    (bounded : ∀ i j, sqDist (p i) (p j) ≤ bound)
    (replace_first :
      sqDist (p 0) (p 2) + sqDist (p 0) (p 3) ≤
        sqDist (p 1) (p 2) + sqDist (p 1) (p 3))
    (replace_second :
      sqDist (p 0) (p 1) + sqDist (p 0) (p 3) ≤
        sqDist (p 1) (p 2) + sqDist (p 2) (p 3))
    (replace_third :
      sqDist (p 0) (p 1) + sqDist (p 0) (p 2) ≤
        sqDist (p 1) (p 3) + sqDist (p 2) (p 3)) :
    sqDist (p 0) (p 1) + sqDist (p 0) (p 2) + sqDist (p 0) (p 3) ≤
      2*bound := by
  obtain ⟨i, small⟩ := four_point_spoke_sum p bound bounded
  simp only [sqDist, dist_comm] at replace_first replace_second replace_third ⊢
  fin_cases i <;>
    simp only [Fin.sum_univ_four, sqDist, dist_self, zero_pow, add_zero, zero_add,
      dist_comm] at small <;>
    linarith only [small, replace_first, replace_second, replace_third]

end Erdos132.FourPointNonacute

#print axioms Erdos132.FourPointNonacute.nonacute_triangle

#print axioms Erdos132.FourPointNonacute.four_point_spoke_sum
#print axioms Erdos132.FourPointNonacute.maximal_triple_spoke_sum
