import FleetHelpers.CappedFourthMoment
import FleetHelpers.TwoPartMass

namespace FleetHelpers.OverflowResource

open scoped BigOperators

theorem exchange_incoming {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p r : ι → ℝ) (b e : κ → ℝ) (edge : ι → κ → ℝ) :
    (∑ j, b j*e j*(∑ i, p i*r i*edge i j)) =
      ∑ i, (p i*(∑ j, b j*e j*edge i j))*r i := by
  calc
    _ = ∑ j, ∑ i, b j*e j*(p i*r i*edge i j) := by simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, b j*e j*(p i*r i*edge i j) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      ring

theorem finite_resource {ι : Type*} [Fintype ι] (p r Y : ι → ℝ) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) (hY : ∀ i, 0 ≤ Y i)
    (ha : 0 ≤ a) (hcap : ∀ i, 0 < r i → Y i ≤ a*(1-r i)) :
    (∑ i, p i*r i)*(∑ i, (p i*Y i)*r i)^2 ≤
      (∑ i, p i*Y i)*a*
        ((∑ i, p i*r i)*(∑ i, p i*(r i)^2) - (∑ i, p i*(r i)^2)^2) := by
  let W := ∑ i, p i*Y i
  let Z := ∑ i, p i*r i
  let D := ∑ i, p i*(r i)^2
  let C := ∑ i, p i*(r i)^3
  let J := ∑ i, (p i*Y i)*r i
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i))
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hr i))
  have hfirst : J^2 ≤ W*(∑ i, (p i*Y i)*(r i)^2) :=
    FleetHelpers.CappedFourthMoment.weighted_cauchy (fun i => p i*Y i) r
      (fun i => mul_nonneg (hp i) (hY i))
  have hsum : (∑ i, (p i*Y i)*(r i)^2) ≤ a*(D-C) := by
    calc
      _ ≤ ∑ i, a*(p i*(r i)^2-p i*(r i)^3) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : r i = 0
        · simp [h]
        · have hpos : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm h)
          have hm := mul_le_mul_of_nonneg_left (hcap i hpos)
            (mul_nonneg (hp i) (sq_nonneg (r i)))
          nlinarith only [hm]
      _ = _ := by
        dsimp [D,C]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hcombined : J^2 ≤ W*a*(D-C) := by
    have h := mul_le_mul_of_nonneg_left hsum hW
    nlinarith only [hfirst,h]
  have hvariance : D^2 ≤ Z*C := by
    have h := FleetHelpers.CappedFourthMoment.weighted_cauchy (fun i => p i*r i) r
      (fun i => mul_nonneg (hp i) (hr i))
    have hd : (∑ i, (p i*r i)*r i) = D := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have hc : (∑ i, (p i*r i)*(r i)^2) = C := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hd,hc] at h
    exact h
  exact FleetHelpers.TwoPartMass.combine_resource J W a Z D C hW ha hZ hcombined hvariance

end FleetHelpers.OverflowResource
