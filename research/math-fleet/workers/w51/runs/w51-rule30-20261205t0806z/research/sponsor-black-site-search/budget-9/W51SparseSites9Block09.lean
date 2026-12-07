import W51SparseSites9Block08

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node96 : check altCol 24 hint 3 14 13445=true := by decide +kernel

theorem node97 : check altCol 24 hint 3 15 21637=true := by decide +kernel

theorem node98 : check altCol 24 hint 3 16 38021=true := by decide +kernel

theorem node99 : check altCol 24 hint 2 18 201861=true := by decide +kernel

theorem node100 : check altCol 24 hint 1 20 857221=true := by decide +kernel

theorem node101 : check altCol 24 hint 1 21 1381509=true := by decide +kernel

theorem node102 : check altCol 24 hint 1 22 2430085=true := by decide +kernel

theorem node103 : check altCol 24 hint 1 23 4527237=true := by decide +kernel

theorem node104 : check altCol 24 hint 1 24 8721541=true := by decide +kernel

theorem node105 : check altCol 24 hint 1 25 17110149=true := by decide +kernel

theorem node106 : check altCol 24 hint 1 26 33887365=true := by decide +kernel

theorem node107 : check altCol 24 hint 1 27 67441797=true := by decide +kernel

#print axioms node107
end W51.SparseSites9
