import W51SparseSites9Block04

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node48 : check altCol 24 hint 6 5 19=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node23 (cons node24 (cons node37 (cons node46 (cons node47 (zero _ _))))))

theorem node49 : check altCol 24 hint 6 6 35=true := by decide +kernel

theorem node50 : check altCol 24 hint 7 2 3=true := 
  assemble (n:=4) (by decide +kernel) (by decide +kernel)
    (cons node0 (cons node13 (cons node48 (cons node49 (zero _ _)))))

theorem node51 : check altCol 24 hint 6 4 13=true := by decide +kernel

theorem node52 : check altCol 24 hint 6 5 21=true := by decide +kernel

theorem node53 : check altCol 24 hint 5 7 101=true := by decide +kernel

theorem node54 : check altCol 24 hint 4 9 421=true := by decide +kernel

theorem node55 : check altCol 24 hint 4 10 677=true := by decide +kernel

theorem node56 : check altCol 24 hint 3 12 3237=true := by decide +kernel

theorem node57 : check altCol 24 hint 3 13 5285=true := by decide +kernel

theorem node58 : check altCol 24 hint 3 14 9381=true := by decide +kernel

theorem node59 : check altCol 24 hint 4 11 1189=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node56 (cons node57 (cons node58 (zero _ _))))

#print axioms node59
end W51.SparseSites9
