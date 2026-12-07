import W51SparseSites9Block09

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node108 : check altCol 24 hint 1 28 134550661=true := by decide +kernel

theorem node109 : check altCol 24 hint 1 29 268768389=true := by decide +kernel

theorem node110 : check altCol 24 hint 1 30 537203845=true := by decide +kernel

theorem node111 : check altCol 24 hint 2 19 332933=true := 
  assemble (n:=11) (by decide +kernel) (by decide +kernel)
    (cons node100 (cons node101 (cons node102 (cons node103 (cons node104 (cons node105 (cons node106 (cons node107 (cons node108 (cons node109 (cons node110 (zero _ _))))))))))))

theorem node112 : check altCol 24 hint 2 20 595077=true := by decide +kernel

theorem node113 : check altCol 24 hint 3 17 70789=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node99 (cons node111 (cons node112 (zero _ _))))

theorem node114 : check altCol 24 hint 3 18 136325=true := by decide +kernel

theorem node115 : check altCol 24 hint 4 13 5253=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node96 (cons node97 (cons node98 (cons node113 (cons node114 (zero _ _))))))

theorem node116 : check altCol 24 hint 4 14 9349=true := by decide +kernel

theorem node117 : check altCol 24 hint 5 11 1157=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node95 (cons node115 (cons node116 (zero _ _))))

theorem node118 : check altCol 24 hint 5 12 2181=true := by decide +kernel

theorem node119 : check altCol 24 hint 6 8 133=true := 
  assemble (n:=4) (by decide +kernel) (by decide +kernel)
    (cons node76 (cons node87 (cons node117 (cons node118 (zero _ _)))))

#print axioms node119
end W51.SparseSites9
