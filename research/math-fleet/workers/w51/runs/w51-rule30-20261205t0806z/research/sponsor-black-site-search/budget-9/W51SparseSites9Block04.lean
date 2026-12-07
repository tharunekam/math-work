import W51SparseSites9Block03

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node36 : check altCol 24 hint 4 10 659=true := by decide +kernel

theorem node37 : check altCol 24 hint 5 8 147=true := 
  assemble (n:=2) (by decide +kernel) (by decide +kernel)
    (cons node35 (cons node36 (zero _ _)))

theorem node38 : check altCol 24 hint 4 10 787=true := by decide +kernel

theorem node39 : check altCol 24 hint 3 12 3347=true := by decide +kernel

theorem node40 : check altCol 24 hint 3 13 5395=true := by decide +kernel

theorem node41 : check altCol 24 hint 3 14 9491=true := by decide +kernel

theorem node42 : check altCol 24 hint 3 15 17683=true := by decide +kernel

theorem node43 : check altCol 24 hint 3 16 34067=true := by decide +kernel

theorem node44 : check altCol 24 hint 4 11 1299=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node39 (cons node40 (cons node41 (cons node42 (cons node43 (zero _ _))))))

theorem node45 : check altCol 24 hint 4 12 2323=true := by decide +kernel

theorem node46 : check altCol 24 hint 5 9 275=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node38 (cons node44 (cons node45 (zero _ _))))

theorem node47 : check altCol 24 hint 5 10 531=true := by decide +kernel

#print axioms node47
end W51.SparseSites9
