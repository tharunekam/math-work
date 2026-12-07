import Mathlib

namespace FleetHelpers.ExcessStability

open scoped BigOperators

theorem excess_marginal_cost {ι : Type*} [Fintype ι] (p e r m incoming : ι → ℝ)
    (hstationary : ∀ i, 8*m i = 6*incoming i - 3*(r i)^2)
    (horth : ∀ i, e i*r i = 0) :
    8*(∑ i, p i*e i*m i) = 6*(∑ i, p i*e i*incoming i) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := congrArg (fun q : ℝ => p i * e i * q) (hstationary i)
  have z := congrArg (fun q : ℝ => p i * r i * q) (horth i)
  dsimp only at h z
  nlinarith only [h,z]

theorem incoming_cost_bound {ι : Type*} [Fintype ι] (p e incoming : ι → ℝ) (opposite : ℝ)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, 0 ≤ e i) (hcap : ∀ i, incoming i ≤ opposite) :
    (∑ i, p i*e i*incoming i) ≤ (∑ i, p i*e i)*opposite := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hcap i) (mul_nonneg (hp i) (he i)))

theorem row_square_lower (L u t w z : ℝ) (hL : 0 ≤ L) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    4*L^2+8*L*w+2*z^2-4*z*t ≤ 4*(L+u+w)^2+2*(t-z)^2 := by
  nlinarith only [mul_nonneg hL hu, mul_nonneg hu hw, sq_nonneg t, sq_nonneg u, sq_nonneg w]

theorem earlier_gap (den value : ℝ) (hden : 0 ≤ den) (hcap : den ≤ 11664)
    (hpositive : 228 ≤ den*value) : 19/972 ≤ value := by
  have hv : 0 ≤ value := by
    by_contra! h
    have hbad := mul_nonpos_of_nonneg_of_nonpos hden h.le
    linarith only [hpositive,hbad]
  have h := mul_le_mul_of_nonneg_right hcap hv
  linarith only [h,hpositive]

theorem four_gap : (19:ℝ)/972 ≤ 761171/24521400 := by norm_num

theorem excess_bound (A B ZA ZB Z T G : ℝ) (hz : 0 < Z) (ht : 0 ≤ T)
    (ha : 0 ≤ ZA) (hzsum : Z = ZA+ZB) (hhalf : 2*Z ≤ 1)
    (hgap : G ≤ -(19/972))
    (hrow : 0 ≤ Z*G+(2*A*(B-1)+6*ZB+4*ZA)*T) :
    19/972*Z ≤ (2*A*(B-1)+3)*T := by
  have hpriced := mul_le_mul_of_nonneg_left hgap hz.le
  have hcap : 6*ZB+4*ZA ≤ 3 := by linarith only [ha,hzsum,hhalf]
  have hcost := mul_le_mul_of_nonneg_right hcap ht
  nlinarith only [hrow,hpriced,hcost]

theorem four_by_four (A B Z T : ℝ) (ha : 0 ≤ A) (ha4 : A ≤ 4)
    (hb4 : B ≤ 4) (ht : 0 ≤ T)
    (hprice : 19/972*Z ≤ (2*A*(B-1)+3)*T) : 19/26244*Z ≤ T := by
  have hterm := mul_le_mul_of_nonneg_left (show B-1 ≤ 3 by linarith only [hb4]) ha
  have hcap : 2*A*(B-1)+3 ≤ 27 := by linarith only [hterm,ha4]
  have hm := mul_le_mul_of_nonneg_right hcap ht
  linarith only [hprice,hm]

end FleetHelpers.ExcessStability
