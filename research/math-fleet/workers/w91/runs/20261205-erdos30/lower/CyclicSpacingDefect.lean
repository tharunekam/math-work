import Mathlib.Tactic

namespace W91.CyclicSpacingDefect

/-- Twelve times the excess of the short-spacing count above the sufficient
quadratic bound, evaluated s steps after the triangular number T_t. -/
def margin (t s : ℤ) : ℤ :=
  let z := t*(t+1)+2*s
  20000*(t*(t+1)*(2*t+1)+6*(t+1)*s)-147*(z+2)^2-150000*(z+2)-60000

theorem endpoint {t : ℤ} (hl : 4 ≤ t) (hu : t ≤ 267) : 0 < margin t 0 := by
  have haux : 0 ≤ (t-4)*(39265-147*t) := mul_nonneg (by omega) (by omega)
  have hb : 26472 ≤ t*(39853-147*t)-130588 := by nlinarith only [haux]
  have hz : 20 ≤ t*(t+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ t-4 by omega) (show 0 ≤ t+5 by omega)]
  have hp := mul_le_mul_of_nonneg_left hb (show 0 ≤ t*(t+1) by omega)
  calc
    0 < t*(t+1)*(t*(39853-147*t)-130588)-360588 := by nlinarith only [hp,hz]
    _ = margin t 0 := by unfold margin; ring

theorem inside_block {t s : ℤ} (ht : 4 ≤ t) (ht' : t ≤ 266)
    (hs : 0 ≤ s) (hs' : s ≤ t+1) : 0 < margin t s := by
  have ha := endpoint ht (show t ≤ 267 by omega)
  have hb := endpoint (t := t+1) (by omega) (by omega)
  by_cases hzero : s = 0
  · simpa [hzero] using ha
  have hl : 0 ≤ (t+1-s)*margin t 0 := mul_nonneg (by omega) ha.le
  have hr : 0 < s*margin (t+1) 0 := mul_pos (by omega) hb
  have hcurve : 0 ≤ 588*(t+1)*s*(t+1-s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by omega)) hs) (by omega)
  have hblend : (t+1)*margin t s =
      (t+1-s)*margin t 0+s*margin (t+1) 0+588*(t+1)*s*(t+1-s) := by
    unfold margin
    ring
  by_contra! hbad
  have hnon := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1 by omega) hbad
  rw [hblend] at hnon
  linarith only [hl,hr,hcurve,hnon]

theorem coarse_threshold {k M e m : ℤ} (hkpos : 0 ≤ k)
    (hM : M ≤ k*k) (he : 7*e ≤ 5*k) (hk : k ≤ 7*(m+1)) :
    M+5000*(e+1) ≤ 49*(m+1)^2+25000*(m+1)+5000 := by
  have hs := mul_nonneg (show 0 ≤ 7*(m+1)-k by omega) (show 0 ≤ 7*(m+1)+k by omega)
  nlinarith only [hM,he,hk,hs]

theorem normalized_gap {k M e Q G : ℤ} (hM : M = k*(k-1)+1+e)
    (hc : 2*M+k*(k-1)+2*Q ≤ 2*k*G)
    (hQ : M+5000*(e+1) < 10000*Q) :
    15001*M < 10000*k*G := by nlinarith only [hM,hc,hQ]

end W91.CyclicSpacingDefect
