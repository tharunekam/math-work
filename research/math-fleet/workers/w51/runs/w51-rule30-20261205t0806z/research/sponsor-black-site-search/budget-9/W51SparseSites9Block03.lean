import W51SparseSites9Block02

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node24 : check altCol 24 hint 5 7 83=true := by decide +kernel

theorem node25 : check altCol 24 hint 3 10 915=true := by decide +kernel

theorem node26 : check altCol 24 hint 3 11 1427=true := by decide +kernel

theorem node27 : check altCol 24 hint 3 12 2451=true := by decide +kernel

theorem node28 : check altCol 24 hint 2 14 12691=true := by decide +kernel

theorem node29 : check altCol 24 hint 2 15 20883=true := by decide +kernel

theorem node30 : check altCol 24 hint 2 16 37267=true := by decide +kernel

theorem node31 : check altCol 24 hint 2 17 70035=true := by decide +kernel

theorem node32 : check altCol 24 hint 2 18 135571=true := by decide +kernel

theorem node33 : check altCol 24 hint 3 13 4499=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node28 (cons node29 (cons node30 (cons node31 (cons node32 (zero _ _))))))

theorem node34 : check altCol 24 hint 3 14 8595=true := by decide +kernel

theorem node35 : check altCol 24 hint 4 9 403=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node25 (cons node26 (cons node27 (cons node33 (cons node34 (zero _ _))))))

#print axioms node35
end W51.SparseSites9
