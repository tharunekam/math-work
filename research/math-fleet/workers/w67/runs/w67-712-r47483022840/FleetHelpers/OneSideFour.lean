import Mathlib

namespace FleetHelpers.OneSideFour

theorem endpoint_discriminant (k : ℝ) (hlo : 1 / 3 ≤ k) (hhi : k ≤ 2 / 3) :
    0 < 5*(5+2*k)*(45*(5+2*k)+432)*(141-260*k+132*k^2) -
      2*k*(35*(5+2*k)+432)^2 := by
  let s := 2-3*k
  have hs : 0 ≤ s := by dsimp [s]; linarith only [hhi]
  have ht : 0 ≤ 1-s := by dsimp [s]; linarith only [hlo]
  have ident : 81 * (5*(5+2*k)*(45*(5+2*k)+432)*(141-260*k+132*k^2) -
      2*k*(35*(5+2*k)+432)^2) =
      2283513 + 70738326*s + 14193960*s^2 + 3711720*s^2*(1-s) + 118800*s^4 := by
    dsimp [s]
    ring
  have hq := mul_nonneg (sq_nonneg s) ht
  nlinarith only [ident, hs, sq_nonneg s, hq, pow_nonneg hs 4]

theorem endpoint_polynomial (k x : ℝ) (hlo : 1 / 3 ≤ k) (hhi : k ≤ 2 / 3) :
    0 < 25*(5+2*k)*k*(141-260*k+132*k^2) -
      40*k*(35*(5+2*k)+432)*x + 40*(45*(5+2*k)+432)*x^2 := by
  let d := 5+2*k
  let a := 35*d+432
  let b := 45*d+432
  let t := 141-260*k+132*k^2
  let p := 5*d*b*t-2*k*a^2
  let q := 25*d*k*t-40*k*a*x+40*b*x^2
  have hk : 0 < k := by linarith only [hlo]
  have hb : 0 < b := by dsimp [b,d]; linarith only [hk]
  have hp : 0 < p := endpoint_discriminant k hlo hhi
  have identity : b*q = 10*(2*b*x-k*a)^2 + 5*k*p := by
    dsimp [q,p]
    ring
  have hpos : 0 < b*q := by nlinarith only [identity, sq_nonneg (2*b*x-k*a), mul_pos hk hp]
  change 0 < q
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb.le h)) hpos

theorem endpoint_normalized (k x value : ℝ) (hlo : 1 / 3 ≤ k) (hhi : k ≤ 2 / 3)
    (hvalue : 40*k*(25*(5+2*k))*value =
      -(25*(5+2*k)*k*(141-260*k+132*k^2)) +
      40*k*(35*(5+2*k)+432)*x - 40*(45*(5+2*k)+432)*x^2) :
    value < 0 := by
  have hk : 0 < k := by linarith only [hlo]
  have hd : 0 < 5+2*k := by linarith only [hk]
  have hscale : 0 ≤ 40*k*(25*(5+2*k)) := by positivity
  have hpoly := endpoint_polynomial k x hlo hhi
  by_contra! h
  have hprod := mul_nonneg hscale h
  linarith only [hpoly,hvalue,hprod]

theorem endpoint_vertex_identity (x : ℝ) :
    -79/120 + (7/5+1296/475)*x - (6453/950)*x^2 =
      -761171/24521400 - (6453/950)*(x-1961/6453)^2 := by
  ring

theorem low_mass_variance (z c k : ℝ) (hz : 0 ≤ z) (hz2 : 2*z ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    0 ≤ (1-2*z)*(4-z*(2*c^2+k^2)) := by
  have hcSq : c^2 ≤ 1 := by nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc1), hc1]
  have hkSq : k^2 ≤ 1 := by nlinarith only [mul_nonneg hk (sub_nonneg.mpr hk1), hk1]
  have hsum : 2*c^2 + k^2 ≤ 3 := by linarith only [hcSq,hkSq]
  have hprod := mul_le_mul_of_nonneg_left hsum hz
  exact mul_nonneg (by linarith only [hz2]) (by linarith only [hprod,hz2])

end FleetHelpers.OneSideFour
