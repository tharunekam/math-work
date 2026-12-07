import W51SparseSites9Block11

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node132 : check altCol 24 hint 3 16 53765=true := by decide +kernel

theorem node133 : check altCol 24 hint 2 18 217605=true := by decide +kernel

theorem node134 : check altCol 24 hint 1 20 872965=true := by decide +kernel

theorem node135 : check altCol 24 hint 1 21 1397253=true := by decide +kernel

theorem node136 : check altCol 24 hint 1 22 2445829=true := by decide +kernel

theorem node137 : check altCol 24 hint 1 23 4542981=true := by decide +kernel

theorem node138 : check altCol 24 hint 1 24 8737285=true := by decide +kernel

theorem node139 : check altCol 24 hint 1 25 17125893=true := by decide +kernel

theorem node140 : check altCol 24 hint 1 26 33903109=true := by decide +kernel

theorem node141 : check altCol 24 hint 1 27 67457541=true := by decide +kernel

theorem node142 : check altCol 24 hint 1 28 134566405=true := by decide +kernel

theorem node143 : check altCol 24 hint 1 29 268784133=true := by decide +kernel

#print axioms node143
end W51.SparseSites9
