prelude
import Init.Omega

namespace FleetHelpers.ThirteenSignedEnvelope

/-- Collect the verified thirteen-point cases. Each premise names a separately
proved finite bound or a precise equality exclusion used at its boundary. -/
theorem signedBound (ordinary holes : Int)
    (twelveDeck : 10*(ordinary-holes) ≤ 13*124)
    (lowHoles : 3*(ordinary-holes)-holes ≤ 475)
    (eight : holes=8 → ordinary≠169)
    (nine : holes=9 → ordinary≠170)
    (ten : holes=10 → ordinary≠171)
    (atMostTwelveHoles : holes≤12 → ordinary≤171)
    (maximum : ordinary≤174) (top : ordinary=174 → 14≤holes) :
    ordinary-holes ≤ 160 := by
  by_cases ok : ordinary-holes ≤ 160
  · exact ok
  · exfalso
    have equality : ordinary-holes=161 := by omega
    have hmin : 8≤holes := by omega
    by_cases hsmall : holes≤12
    · have limit := atMostTwelveHoles hsmall
      have cases : holes=8 ∨ holes=9 ∨ holes=10 := by omega
      rcases cases with h | h | h
      · exact eight h (by omega)
      · exact nine h (by omega)
      · exact ten h (by omega)
    · have atTop : ordinary=174 := by omega
      have n := top atTop
      omega

/-- Summing over all thirteen-point deletions counts each retained triple
eleven times on fourteen points. The later steps use the same double count. -/
theorem throughEighteen (f14 f15 f16 f17 f18 : Int)
    (h14 : 11*f14≤14*160) (h15 : 12*f15≤15*f14)
    (h16 : 13*f16≤16*f15) (h17 : 14*f17≤17*f16) (h18 : 15*f18≤18*f17) :
    f14≤203 ∧ f15≤253 ∧ f16≤311 ∧ f17≤377 ∧ f18≤452 := by omega

end FleetHelpers.ThirteenSignedEnvelope
