import W51SparseSites9Block01

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node12 : check altCol 24 hint 5 6 43=true := by decide +kernel

theorem node13 : check altCol 24 hint 6 4 11=true := 
  assemble (n:=2) (by decide +kernel) (by decide +kernel)
    (cons node11 (cons node12 (zero _ _)))

theorem node14 : check altCol 24 hint 4 7 115=true := by decide +kernel

theorem node15 : check altCol 24 hint 4 8 179=true := by decide +kernel

theorem node16 : check altCol 24 hint 3 10 819=true := by decide +kernel

theorem node17 : check altCol 24 hint 3 11 1331=true := by decide +kernel

theorem node18 : check altCol 24 hint 3 12 2355=true := by decide +kernel

theorem node19 : check altCol 24 hint 3 13 4403=true := by decide +kernel

theorem node20 : check altCol 24 hint 3 14 8499=true := by decide +kernel

theorem node21 : check altCol 24 hint 4 9 307=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node16 (cons node17 (cons node18 (cons node19 (cons node20 (zero _ _))))))

theorem node22 : check altCol 24 hint 4 10 563=true := by decide +kernel

theorem node23 : check altCol 24 hint 5 6 51=true := 
  assemble (n:=4) (by decide +kernel) (by decide +kernel)
    (cons node14 (cons node15 (cons node21 (cons node22 (zero _ _)))))

#print axioms node23
end W51.SparseSites9
