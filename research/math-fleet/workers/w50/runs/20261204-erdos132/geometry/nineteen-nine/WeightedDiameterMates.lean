import Mathlib

namespace Erdos132.WeightedDiameterMates

open scoped BigOperators

/-- Three weights summing to one have pair-product sum at most one third. -/
theorem three_weight_product_bound (weight : Fin 3 → ℝ)
    (weight_sum : ∑ i, weight i = 1) :
    3*(weight 0*weight 1+weight 0*weight 2+weight 1*weight 2) ≤ 1 := by
  have squared := congrArg (fun value : ℝ => value^2) weight_sum
  simp only [Fin.sum_univ_three] at squared
  nlinarith only [squared, sq_nonneg (weight 0-weight 1),
    sq_nonneg (weight 0-weight 2), sq_nonneg (weight 1-weight 2)]

/-- The variance of three weighted planar vectors equals the weighted sum
of their three pairwise squared separations. -/
theorem weighted_variance_identity (weight horizontal vertical : Fin 3 → ℝ)
    (weight_sum : ∑ i, weight i = 1) :
    let meanX := ∑ i, weight i*horizontal i
    let meanY := ∑ i, weight i*vertical i
    (∑ i, weight i*((horizontal i-meanX)^2+(vertical i-meanY)^2)) =
      weight 0*weight 1*((horizontal 0-horizontal 1)^2+(vertical 0-vertical 1)^2) +
      weight 0*weight 2*((horizontal 0-horizontal 2)^2+(vertical 0-vertical 2)^2) +
      weight 1*weight 2*((horizontal 1-horizontal 2)^2+(vertical 1-vertical 2)^2) := by
  dsimp only
  simp only [Fin.sum_univ_three] at weight_sum ⊢
  linear_combination
    ((weight 0*horizontal 0+weight 1*horizontal 1+weight 2*horizontal 2)^2 +
      (weight 0*vertical 0+weight 1*vertical 1+weight 2*vertical 2)^2 -
      (weight 0*(horizontal 0^2+vertical 0^2) +
        weight 1*(horizontal 1^2+vertical 1^2) +
        weight 2*(horizontal 2^2+vertical 2^2)))*weight_sum

/-- Three minimum neighbors whose convex combination is the observer
cannot all have diameter mates in the short-radius disk. -/
theorem weighted_three_mates_impossible
    (weight x y r z : Fin 3 → ℝ) {h D t : ℝ}
    (weight_nonnegative : ∀ i, 0 ≤ weight i)
    (weight_sum : ∑ i, weight i = 1)
    (centered_x : ∑ i, weight i*x i = 0)
    (centered_y : ∑ i, weight i*y i = 0)
    (h_positive : 0 < h) (minimum_positive : 0 < t)
    (old_lengths : ∀ i, x i^2+y i^2 = t^2)
    (mate_inside : ∀ i, r i^2+z i^2 ≤ 1)
    (paired_diameters : ∀ i, (r i-x i)^2+(z i-y i)^2 = D^2)
    (mate_separations : ∀ i j, i < j → (r i-r j)^2+(z i-z j)^2 ≤ D^2)
    (diameter_value : D^2 = 1+t^2+2*h*t)
    (height_gap : D^2 < 3*h^2) : False := by
  let meanX := ∑ i, weight i*r i
  let meanY := ∑ i, weight i*z i
  let variance := ∑ i, weight i*((r i-meanX)^2+(z i-meanY)^2)
  let projection := ∑ i, weight i*(x i*r i+y i*z i)
  have projection_each (i : Fin 3) : x i*r i+y i*z i ≤ -(h*t) := by
    have old := old_lengths i
    have mate := mate_inside i
    have diameter := paired_diameters i
    nlinarith only [old, mate, diameter, diameter_value]
  have projection_bound : projection ≤ -(h*t) := by
    calc
      projection ≤ ∑ i, weight i*(-(h*t)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (projection_each i) (weight_nonnegative i)
      _ = -(h*t) := by rw [← Finset.sum_mul, weight_sum, one_mul]
  have variance_eq :
      variance =
        weight 0*weight 1*((r 0-r 1)^2+(z 0-z 1)^2) +
        weight 0*weight 2*((r 0-r 2)^2+(z 0-z 2)^2) +
        weight 1*weight 2*((r 1-r 2)^2+(z 1-z 2)^2) :=
    weighted_variance_identity weight r z weight_sum
  have first_pair := mul_le_mul_of_nonneg_left
    (mate_separations 0 1 (by decide))
    (mul_nonneg (weight_nonnegative 0) (weight_nonnegative 1))
  have second_pair := mul_le_mul_of_nonneg_left
    (mate_separations 0 2 (by decide))
    (mul_nonneg (weight_nonnegative 0) (weight_nonnegative 2))
  have third_pair := mul_le_mul_of_nonneg_left
    (mate_separations 1 2 (by decide))
    (mul_nonneg (weight_nonnegative 1) (weight_nonnegative 2))
  have weighted_pairs := mul_le_mul_of_nonneg_right
    (three_weight_product_bound weight weight_sum) (sq_nonneg D)
  have variance_bound : 3*variance ≤ D^2 := by
    nlinarith only [variance_eq, first_pair, second_pair, third_pair, weighted_pairs]
  let squares := ∑ i, weight i*
    ((t*(r i-meanX)+h*x i)^2+(t*(z i-meanY)+h*y i)^2)
  have squares_nonnegative : 0 ≤ squares := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (weight_nonnegative i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have squares_identity :
      squares = t^2*variance+2*t*h*projection+h^2*t^2 := by
    have length_zero := old_lengths 0
    have length_one := old_lengths 1
    have length_two := old_lengths 2
    dsimp only [squares, variance, projection, meanX, meanY]
    simp only [Fin.sum_univ_three] at centered_x centered_y weight_sum ⊢
    linear_combination
      -(2*t*h*(weight 0*r 0+weight 1*r 1+weight 2*r 2))*centered_x -
      (2*t*h*(weight 0*z 0+weight 1*z 1+weight 2*z 2))*centered_y +
      h^2*weight 0*length_zero + h^2*weight 1*length_one +
      h^2*weight 2*length_two + h^2*t^2*weight_sum
  have scaled_variance := mul_le_mul_of_nonneg_right variance_bound (sq_nonneg t)
  have scaled_projection := mul_le_mul_of_nonneg_left projection_bound
    (show 0 ≤ 6*t*h by positivity)
  have strict_gap := mul_pos (show 0 < 3*h^2-D^2 by linarith only [height_gap])
    (mul_pos minimum_positive minimum_positive)
  nlinarith only [squares_nonnegative, squares_identity, scaled_variance,
    scaled_projection, strict_gap]

end Erdos132.WeightedDiameterMates

#print axioms Erdos132.WeightedDiameterMates.three_weight_product_bound
#print axioms Erdos132.WeightedDiameterMates.weighted_variance_identity
#print axioms Erdos132.WeightedDiameterMates.weighted_three_mates_impossible
