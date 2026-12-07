import W51SparseSites9Block12

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node144 : check altCol 24 hint 1 30 537219589=true := by decide +kernel

theorem node145 : check altCol 24 hint 2 19 348677=true := 
  assemble (n:=11) (by decide +kernel) (by decide +kernel)
    (cons node134 (cons node135 (cons node136 (cons node137 (cons node138 (cons node139 (cons node140 (cons node141 (cons node142 (cons node143 (cons node144 (zero _ _))))))))))))

theorem node146 : check altCol 24 hint 2 20 610821=true := by decide +kernel

theorem node147 : check altCol 24 hint 3 17 86533=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node133 (cons node145 (cons node146 (zero _ _))))

theorem node148 : check altCol 24 hint 3 18 152069=true := by decide +kernel

theorem node149 : check altCol 24 hint 4 15 20997=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node132 (cons node147 (cons node148 (zero _ _))))

theorem node150 : check altCol 24 hint 4 16 37381=true := by decide +kernel

theorem node151 : check altCol 24 hint 5 13 4613=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node131 (cons node149 (cons node150 (zero _ _))))

theorem node152 : check altCol 24 hint 5 14 8709=true := by decide +kernel

theorem node153 : check altCol 24 hint 6 10 517=true := 
  assemble (n:=4) (by decide +kernel) (by decide +kernel)
    (cons node121 (cons node130 (cons node151 (cons node152 (zero _ _)))))

theorem node154 : check altCol 24 hint 5 12 3077=true := by decide +kernel

theorem node155 : check altCol 24 hint 3 15 29701=true := by decide +kernel

#print axioms node155
end W51.SparseSites9
