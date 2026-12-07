import FleetHelpers.CappedFourthMoment

namespace FleetHelpers.RankCover

open scoped BigOperators

theorem incoming_floor (B U : ℝ) (hB : 1 ≤ B) (hU : 0 ≤ U) (hcap : U ≤ B) :
    B * max (1-U) 0 ≤ B-U := by
  by_cases h : U ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hU]
  · rw [max_eq_right (by linarith only [le_of_not_ge h])]
    linarith only [hcap]

theorem minimum_class (x y v w : ℝ) (h : x-y=v-w) :
    min x y = x-max (v-w) 0 := by
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy,max_eq_right (by linarith only [h,hxy])]
    ring
  · have hyx := le_of_not_ge hxy
    rw [min_eq_right hyx,max_eq_left (by linarith only [h,hyx])]
    linarith only [h]

theorem rectangle_deficit (x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hux : u ≤ x) (hvy : v ≤ y) :
    (max (min x y-(u+v)) 0)^2 ≤ (x-u)*(y-v) := by
  let g := max (min x y-(u+v)) 0
  have hg : 0 ≤ g := le_max_right _ _
  have hx : g ≤ x-u := max_le (by linarith only [min_le_left x y,hv]) (sub_nonneg.mpr hux)
  have hy : g ≤ y-v := max_le (by linarith only [min_le_right x y,hu]) (sub_nonneg.mpr hvy)
  change g^2 ≤ (x-u)*(y-v)
  simpa only [pow_two] using mul_le_mul hx hy hg (sub_nonneg.mpr hux)

theorem weighted_deficit {ι : Type*} [Fintype ι] (p g area : ι → ℝ)
    (L : ℝ) (hp : ∀ i, 0 ≤ p i) (hL : 0 ≤ L)
    (hleft : L ≤ ∑ i, p i*g i) (hr : ∀ i, (g i)^2 ≤ area i) :
    L^2 ≤ (∑ i, p i)*(∑ i, p i*area i) := by
  have hc := CappedFourthMoment.weighted_cauchy p g hp
  have hw : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
  have he : (∑ i, p i*(g i)^2) ≤ ∑ i, p i*area i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (hp i))
  have hsq := mul_nonneg (sub_nonneg.mpr hleft) (add_nonneg (hL.trans hleft) hL)
  have hm := mul_le_mul_of_nonneg_left he hw
  nlinarith only [hc,hsq,hm]

theorem rank_price (B incoming r marginal upperRank deficit : ℝ)
    (stationary : 8*marginal = 6*incoming-3*r^2)
    (hdef : B*incoming-upperRank-marginal ≤ deficit) (hn : 0 ≤ deficit) :
    max ((B-3/4)*incoming+(3/8)*r^2-upperRank) 0 ≤ deficit := by
  apply max_le _ hn
  linarith only [stationary,hdef]

theorem maximum_exclusion (B incoming r marginal : ℝ) (hB : 1 ≤ B) (hi : 0 < incoming)
    (hcap : B*incoming ≤ marginal)
    (stationary : 8*marginal = 6*incoming-3*r^2) : False := by
  have h := mul_le_mul_of_nonneg_right hB hi.le
  nlinarith only [h,hcap,stationary,sq_nonneg r,hi]

end FleetHelpers.RankCover
