import W51SparseSites9Hint

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node0 : check altCol 24 hint 6 3 7=true := by decide +kernel

theorem node1 : check altCol 24 hint 4 6 59=true := by decide +kernel

theorem node2 : check altCol 24 hint 4 7 91=true := by decide +kernel

theorem node3 : check altCol 24 hint 4 8 155=true := by decide +kernel

theorem node4 : check altCol 24 hint 3 10 795=true := by decide +kernel

theorem node5 : check altCol 24 hint 3 11 1307=true := by decide +kernel

theorem node6 : check altCol 24 hint 3 12 2331=true := by decide +kernel

theorem node7 : check altCol 24 hint 3 13 4379=true := by decide +kernel

theorem node8 : check altCol 24 hint 3 14 8475=true := by decide +kernel

theorem node9 : check altCol 24 hint 4 9 283=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node4 (cons node5 (cons node6 (cons node7 (cons node8 (zero _ _))))))

theorem node10 : check altCol 24 hint 4 10 539=true := by decide +kernel

theorem node11 : check altCol 24 hint 5 5 27=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node1 (cons node2 (cons node3 (cons node9 (cons node10 (zero _ _))))))

#print axioms node11
end W51.SparseSites9
