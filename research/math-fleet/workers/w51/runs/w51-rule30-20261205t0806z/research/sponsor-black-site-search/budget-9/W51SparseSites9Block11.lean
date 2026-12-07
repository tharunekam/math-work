import W51SparseSites9Block10

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node120 : check altCol 24 hint 6 9 261=true := by decide +kernel

theorem node121 : check altCol 24 hint 5 11 1541=true := by decide +kernel

theorem node122 : check altCol 24 hint 3 14 14853=true := by decide +kernel

theorem node123 : check altCol 24 hint 2 16 55813=true := by decide +kernel

theorem node124 : check altCol 24 hint 2 17 88581=true := by decide +kernel

theorem node125 : check altCol 24 hint 2 18 154117=true := by decide +kernel

theorem node126 : check altCol 24 hint 3 15 23045=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node123 (cons node124 (cons node125 (zero _ _))))

theorem node127 : check altCol 24 hint 3 16 39429=true := by decide +kernel

theorem node128 : check altCol 24 hint 4 13 6661=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node122 (cons node126 (cons node127 (zero _ _))))

theorem node129 : check altCol 24 hint 4 14 10757=true := by decide +kernel

theorem node130 : check altCol 24 hint 5 12 2565=true := 
  assemble (n:=2) (by decide +kernel) (by decide +kernel)
    (cons node128 (cons node129 (zero _ _)))

theorem node131 : check altCol 24 hint 4 14 12805=true := by decide +kernel

#print axioms node131
end W51.SparseSites9
