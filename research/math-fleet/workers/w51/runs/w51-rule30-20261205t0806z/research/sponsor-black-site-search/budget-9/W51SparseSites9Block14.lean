import W51SparseSites9Block13

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node156 : check altCol 24 hint 3 16 46085=true := by decide +kernel

theorem node157 : check altCol 24 hint 2 18 209925=true := by decide +kernel

theorem node158 : check altCol 24 hint 1 20 865285=true := by decide +kernel

theorem node159 : check altCol 24 hint 1 21 1389573=true := by decide +kernel

theorem node160 : check altCol 24 hint 1 22 2438149=true := by decide +kernel

theorem node161 : check altCol 24 hint 1 23 4535301=true := by decide +kernel

theorem node162 : check altCol 24 hint 1 24 8729605=true := by decide +kernel

theorem node163 : check altCol 24 hint 1 25 17118213=true := by decide +kernel

theorem node164 : check altCol 24 hint 1 26 33895429=true := by decide +kernel

theorem node165 : check altCol 24 hint 1 27 67449861=true := by decide +kernel

theorem node166 : check altCol 24 hint 1 28 134558725=true := by decide +kernel

theorem node167 : check altCol 24 hint 1 29 268776453=true := by decide +kernel

#print axioms node167
end W51.SparseSites9
