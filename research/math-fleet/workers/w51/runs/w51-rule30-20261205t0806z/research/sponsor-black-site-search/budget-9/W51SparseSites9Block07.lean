import W51SparseSites9Block06

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node72 : check altCol 24 hint 5 11 1061=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node66 (cons node70 (cons node71 (zero _ _))))

theorem node73 : check altCol 24 hint 5 12 2085=true := by decide +kernel

theorem node74 : check altCol 24 hint 6 6 37=true := 
  assemble (n:=6) (by decide +kernel) (by decide +kernel)
    (cons node53 (cons node61 (cons node62 (cons node65 (cons node72 (cons node73 (zero _ _)))))))

theorem node75 : check altCol 24 hint 6 7 69=true := by decide +kernel

theorem node76 : check altCol 24 hint 5 9 389=true := by decide +kernel

theorem node77 : check altCol 24 hint 3 12 3717=true := by decide +kernel

theorem node78 : check altCol 24 hint 2 14 13957=true := by decide +kernel

theorem node79 : check altCol 24 hint 2 15 22149=true := by decide +kernel

theorem node80 : check altCol 24 hint 2 16 38533=true := by decide +kernel

theorem node81 : check altCol 24 hint 2 17 71301=true := by decide +kernel

theorem node82 : check altCol 24 hint 2 18 136837=true := by decide +kernel

theorem node83 : check altCol 24 hint 3 13 5765=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node78 (cons node79 (cons node80 (cons node81 (cons node82 (zero _ _))))))

#print axioms node83
end W51.SparseSites9
