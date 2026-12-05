import Mathlib.Tactic

namespace W91.UniformSpacingBridge

/-- Six times the excess of the triangular spacing-count certificate over
the worst Bose threshold on a block starting at T_t. The same threshold
dominates the Singer one for orders at least four. -/
def margin (t s : ℤ) : ℤ :=
  let z := t*(t+1)+2*s
  10000*(t*(t+1)*(2*t+1)+6*(t+1)*s)-6*(z*z+5002*z)

theorem endpoint {t : ℤ} (hl : 2 ≤ t) (hu : t ≤ 3330) : 0 < margin t 0 := by
  have haux : 0 ≤ (t-2)*(9991-3*t) :=
    mul_nonneg (by omega) (by omega)
  have hb : 0 < t*(9997-3*t)-10006 := by nlinarith only [haux]
  have hp : 0 < 2*(t*(t+1))*(t*(9997-3*t)-10006) :=
    mul_pos (mul_pos (by norm_num) (mul_pos (by omega) (by omega))) hb
  calc
    0 < 2*(t*(t+1))*(t*(9997-3*t)-10006) := hp
    _ = margin t 0 := by unfold margin; ring

theorem block_positive {t s : ℤ} (hl : 2 ≤ t) (hu : t ≤ 3329)
    (hs : 0 ≤ s) (hs' : s ≤ t+1) : 0 < margin t s := by
  have ha := endpoint hl (show t ≤ 3330 by omega)
  have hb := endpoint (t := t+1) (by omega) (by omega)
  by_cases hz : s = 0
  · simpa [hz] using ha
  have leftTerm : 0 ≤ (t+1-s)*margin t 0 := mul_nonneg (by omega) ha.le
  have rightTerm : 0 < s*margin (t+1) 0 := mul_pos (by omega) hb
  have curve : 0 ≤ 24*(t+1)*s*(t+1-s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by omega)) hs) (by omega)
  have blend : (t+1)*margin t s =
      (t+1-s)*margin t 0 + s*margin (t+1) 0 + 24*(t+1)*s*(t+1-s) := by
    unfold margin
    ring
  by_contra! hn
  have hnon := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1 by omega) hn
  rw [blend] at hnon
  linarith only [leftTerm, rightTerm, curve, hnon]

/-- Convert the triangular estimate and exact short-spacing count into
the strict normalized bound without rounding the largest gap. -/
theorem bose_of_count {q Q G : ℤ}
    (hc : 2*((q*q-1)+Q)+q*(q-1) ≤ 2*q*G)
    (hb : q*q-1+5000*(q-1) < 10000*Q) :
    15001*(q*q-1) < 10000*q*G := by
  nlinarith only [hc,hb]

theorem singer_of_count {r Q G : ℤ}
    (hc : 2*((r*r+r+1)+Q)+r*(r+1) ≤ 2*(r+1)*G)
    (hb : r*r+r+1+5000 < 10000*Q) :
    15001*(r*r+r+1) < 10000*(r+1)*G := by
  nlinarith only [hc,hb]

end W91.UniformSpacingBridge
