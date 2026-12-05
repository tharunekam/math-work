import Init

namespace MO515077.PrimitivePacketCoverage

/-- The positive part of the two linear primitive Fourier gains, with the
common denominator 33640 and the slope denominator 1000 cleared. -/
private def gain (a v w : Int) : Int :=
  max 0 (min (2567*a*v-67280000*w) (33640000*w-433*a*v))

theorem top_band (v w : Int) (_hw : 0 < w) (h₁ : w ≤ v) (h₂ : 29*v ≤ 40*w) :
    33875480*w ≤ 2*gain 33640 v w+gain 24389 v w := by
  unfold gain
  omega

theorem second_band (v w : Int) (_hw : 0 < w) (h₁ : w ≤ v) (h₂ : 29*v ≤ 40*w) :
    33875480*w ≤ 2*gain 46400 v w+gain 33640 v w+gain 24389 v w := by
  unfold gain
  omega

theorem third_band (v w : Int) (_hw : 0 < w) (h₁ : w ≤ v) (h₂ : 29*v ≤ 40*w) :
    33875480*w ≤ 2*gain 64000 v w+gain 46400 v w+gain 33640 v w+gain 24389 v w := by
  unfold gain
  omega

theorem stationary_band (v w : Int) (_hw : 0 < w) (h₁ : w ≤ v) (h₂ : 29*v ≤ 40*w) :
    33875480*w ≤ gain 64000 v w+gain 46400 v w+gain 33640 v w+gain 24389 v w := by
  unfold gain
  omega

end MO515077.PrimitivePacketCoverage

#print axioms MO515077.PrimitivePacketCoverage.top_band
#print axioms MO515077.PrimitivePacketCoverage.second_band
#print axioms MO515077.PrimitivePacketCoverage.third_band
#print axioms MO515077.PrimitivePacketCoverage.stationary_band

