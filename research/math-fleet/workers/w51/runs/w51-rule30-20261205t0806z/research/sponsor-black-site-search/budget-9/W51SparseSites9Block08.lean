import W51SparseSites9Block07

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node84 : check altCol 24 hint 3 14 9861=true := by decide +kernel

theorem node85 : check altCol 24 hint 4 11 1669=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node77 (cons node83 (cons node84 (zero _ _))))

theorem node86 : check altCol 24 hint 4 12 2693=true := by decide +kernel

theorem node87 : check altCol 24 hint 5 10 645=true := 
  assemble (n:=2) (by decide +kernel) (by decide +kernel)
    (cons node85 (cons node86 (zero _ _)))

theorem node88 : check altCol 24 hint 2 14 15493=true := by decide +kernel

theorem node89 : check altCol 24 hint 2 15 23685=true := by decide +kernel

theorem node90 : check altCol 24 hint 2 16 40069=true := by decide +kernel

theorem node91 : check altCol 24 hint 2 17 72837=true := by decide +kernel

theorem node92 : check altCol 24 hint 2 18 138373=true := by decide +kernel

theorem node93 : check altCol 24 hint 3 13 7301=true := 
  assemble (n:=5) (by decide +kernel) (by decide +kernel)
    (cons node88 (cons node89 (cons node90 (cons node91 (cons node92 (zero _ _))))))

theorem node94 : check altCol 24 hint 3 14 11397=true := by decide +kernel

theorem node95 : check altCol 24 hint 4 12 3205=true := 
  assemble (n:=2) (by decide +kernel) (by decide +kernel)
    (cons node93 (cons node94 (zero _ _)))

#print axioms node95
end W51.SparseSites9
