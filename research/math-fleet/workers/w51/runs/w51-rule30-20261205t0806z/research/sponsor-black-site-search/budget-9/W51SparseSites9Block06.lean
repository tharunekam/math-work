import W51SparseSites9Block05

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node60 : check altCol 24 hint 4 12 2213=true := by decide +kernel

theorem node61 : check altCol 24 hint 5 8 165=true := 
  assemble (n:=4) (by decide +kernel) (by decide +kernel)
    (cons node54 (cons node55 (cons node59 (cons node60 (zero _ _)))))

theorem node62 : check altCol 24 hint 5 9 293=true := by decide +kernel

theorem node63 : check altCol 24 hint 4 11 1573=true := by decide +kernel

theorem node64 : check altCol 24 hint 4 12 2597=true := by decide +kernel

theorem node65 : check altCol 24 hint 5 10 549=true := 
  assemble (n:=2) (by decide +kernel) (by decide +kernel)
    (cons node63 (cons node64 (zero _ _)))

theorem node66 : check altCol 24 hint 4 12 3109=true := by decide +kernel

theorem node67 : check altCol 24 hint 3 14 13349=true := by decide +kernel

theorem node68 : check altCol 24 hint 3 15 21541=true := by decide +kernel

theorem node69 : check altCol 24 hint 3 16 37925=true := by decide +kernel

theorem node70 : check altCol 24 hint 4 13 5157=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node67 (cons node68 (cons node69 (zero _ _))))

theorem node71 : check altCol 24 hint 4 14 9253=true := by decide +kernel

#print axioms node71
end W51.SparseSites9
