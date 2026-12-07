import Mathlib

namespace FleetHelpers.FivePricePolynomials

theorem small_weight (w : ℝ) (hlo : 0 ≤ w) (hhi : w ≤ (1/5:ℝ)) :
    0 < 24 - 180*w + 900*w^2 - 2685*w^3 := by
  let u := w-0
  let v := (1/5:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((1500:ℝ)*((1/5:ℝ)-0)^3)*(24 - 180*w + 900*w^2 - 2685*w^3) =
      (3780:ℝ)*((1/5:ℝ)-0)^3 + (32220*v^3+42660*u*v^2+42660*u^2*v) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 32220*v^3+42660*u*v^2+42660*u^2*v := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (1500:ℝ)*((1/5:ℝ)-0)^3) hbad
  nlinarith only [cert,nonneg,hzero]

theorem quadratic_five_left (w : ℝ) (hlo : (1/5:ℝ) ≤ w) (hhi : w ≤ (9/40:ℝ)) :
    0 < -45 + 888*w - 5880*w^2 + 15600*w^3 - 13560*w^4 := by
  let u := w-(1/5:ℝ)
  let v := (9/40:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((19200000000:ℝ)*((9/40:ℝ)-(1/5:ℝ))^4)*(-45 + 888*w - 5880*w^2 + 15600*w^3 - 13560*w^4) =
      (1266300000:ℝ)*((9/40:ℝ)-(1/5:ℝ))^4 + (8410500000*v^4+21200400000*u*v^3+15845400000*u^2*v^2+3157200000*u^3*v) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 8410500000*v^4+21200400000*u*v^3+15845400000*u^2*v^2+3157200000*u^3*v := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (19200000000:ℝ)*((9/40:ℝ)-(1/5:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem quadratic_five_right (w : ℝ) (hlo : (9/40:ℝ) ≤ w) (hhi : w ≤ (1/4:ℝ)) :
    0 < -45 + 888*w - 5880*w^2 + 15600*w^3 - 13560*w^4 := by
  let u := w-(9/40:ℝ)
  let v := (1/4:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((7864320000:ℝ)*((1/4:ℝ)-(9/40:ℝ))^4)*(-45 + 888*w - 5880*w^2 + 15600*w^3 - 13560*w^4) =
      (195379200:ℝ)*((1/4:ℝ)-(9/40:ℝ))^4 + (323297280*v^4+670924800*u^2*v^2+3052339200*u^3*v+2016460800*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 323297280*v^4+670924800*u^2*v^2+3052339200*u^3*v+2016460800*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (7864320000:ℝ)*((1/4:ℝ)-(9/40:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem quadratic_four (w : ℝ) (hlo : (1/4:ℝ) ≤ w) (hhi : w ≤ (1/3:ℝ)) :
    0 < -36 + 564*w - 2880*w^2 + 5760*w^3 - 3620*w^4 := by
  let u := w-(1/4:ℝ)
  let v := (1/3:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((248832:ℝ)*((1/3:ℝ)-(1/4:ℝ))^4)*(-36 + 564*w - 2880*w^2 + 5760*w^3 - 3620*w^4) =
      (6912:ℝ)*((1/3:ℝ)-(1/4:ℝ))^4 + (206928*v^4+366336*u*v^3+36864*u^3*v+152832*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 206928*v^4+366336*u*v^3+36864*u^3*v+152832*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (248832:ℝ)*((1/3:ℝ)-(1/4:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem linear_four (w : ℝ) (hlo : (1/4:ℝ) ≤ w) (hhi : w ≤ (1/3:ℝ)) :
    0 < -12*w + 240*w^3 - 120*w^4 := by
  let u := w-(1/4:ℝ)
  let v := (1/3:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((248832:ℝ)*((1/3:ℝ)-(1/4:ℝ))^4)*(-12*w + 240*w^3 - 120*w^4) =
      (69984:ℝ)*((1/3:ℝ)-(1/4:ℝ))^4 + (528768*u*v^3+1819584*u^2*v^2+2070144*u^3*v+777888*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 528768*u*v^3+1819584*u^2*v^2+2070144*u^3*v+777888*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (248832:ℝ)*((1/3:ℝ)-(1/4:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem quadratic_three (w : ℝ) (hlo : (1/3:ℝ) ≤ w) (hhi : w ≤ (1/2:ℝ)) :
    0 < -27 + 312*w - 1116*w^2 + 1512*w^3 - 596*w^4 := by
  let u := w-(1/3:ℝ)
  let v := (1/2:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((15552:ℝ)*((1/2:ℝ)-(1/3:ℝ))^4)*(-27 + 312*w - 1116*w^2 + 1512*w^3 - 596*w^4) =
      (4320:ℝ)*((1/2:ℝ)-(1/3:ℝ))^4 + (21216*v^4+42624*u*v^3+8640*u^3*v+22896*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 21216*v^4+42624*u*v^3+8640*u^3*v+22896*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (15552:ℝ)*((1/2:ℝ)-(1/3:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem linear_three (w : ℝ) (hlo : (1/3:ℝ) ≤ w) (hhi : w ≤ (1/2:ℝ)) :
    0 < -12*w + 144*w^3 - 56*w^4 := by
  let u := w-(1/3:ℝ)
  let v := (1/2:ℝ)-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((15552:ℝ)*((1/2:ℝ)-(1/3:ℝ))^4)*(-12*w + 144*w^3 - 56*w^4) =
      (9984:ℝ)*((1/2:ℝ)-(1/3:ℝ))^4 + (71808*u*v^3+261504*u^2*v^2+312576*u^3*v+122208*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 71808*u*v^3+261504*u^2*v^2+312576*u^3*v+122208*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (15552:ℝ)*((1/2:ℝ)-(1/3:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem quadratic_two (w : ℝ) (hlo : (1/2:ℝ) ≤ w) (hhi : w ≤ 1) :
    0 < -18 + 132*w - 264*w^2 + 192*w^3 - 34*w^4 := by
  let u := w-(1/2:ℝ)
  let v := 1-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((192:ℝ)*(1-(1/2:ℝ))^4)*(-18 + 132*w - 264*w^2 + 192*w^3 - 34*w^4) =
      (288:ℝ)*(1-(1/2:ℝ))^4 + (456*v^4+1344*u*v^3+768*u^3*v+1248*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 456*v^4+1344*u*v^3+768*u^3*v+1248*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (192:ℝ)*(1-(1/2:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem linear_two (w : ℝ) (hlo : (1/2:ℝ) ≤ w) (hhi : w ≤ 1) :
    0 < -12*w + 72*w^3 - 20*w^4 := by
  let u := w-(1/2:ℝ)
  let v := 1-w
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have cert : ((192:ℝ)*(1-(1/2:ℝ))^4)*(-12*w + 72*w^3 - 20*w^4) =
      (336:ℝ)*(1-(1/2:ℝ))^4 + (3072*u*v^3+12960*u^2*v^2+17472*u^3*v+7344*u^4) := by
    dsimp [u,v]
    ring
  have nonneg : 0 ≤ 3072*u*v^3+12960*u^2*v^2+17472*u^3*v+7344*u^4 := by positivity
  by_contra! hbad
  have hzero := mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (192:ℝ)*(1-(1/2:ℝ))^4) hbad
  nlinarith only [cert,nonneg,hzero]

theorem singleton_budget (h r w : ℝ) (hh : 2 ≤ h) (hr : 0 ≤ r)
    (hrw : r ≤ w) : 3*h*r^2 ≤ 3*(r+(h-1)*w)^2-h*(h-1)*w^2 := by
  have hw : 0 ≤ w := hr.trans hrw
  have hp := mul_nonneg hr (show 0 ≤ 2*w-r by linarith only [hrw,hw])
  have hq := mul_nonneg (show 0 ≤ 2*h-3 by linarith only [hh]) (sq_nonneg w)
  have he := mul_nonneg (show 0 ≤ h-1 by linarith only [hh])
    (show 0 ≤ 3*r*(2*w-r)+(2*h-3)*w^2 by nlinarith only [hp,hq])
  nlinarith only [he]

theorem low_weight_budget (h r w : ℝ) (hh : 1 ≤ h) :
    w*h*(6*r+3*w) ≤ 3*((r+h*w)^2-r^2)-w^2*h*(h-1) := by
  have hp := mul_nonneg (show 0 ≤ h by linarith only [hh]) (sub_nonneg.mpr hh)
  have he := mul_nonneg hp (sq_nonneg w)
  nlinarith only [he]

end FleetHelpers.FivePricePolynomials
