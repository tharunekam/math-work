import W51SparseSites9Block14

namespace W51.SparseSites9
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorBlackSiteCertificate (check)
open W51.SponsorBlackSiteBlocks (assemble cons zero)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem node168 : check altCol 24 hint 1 30 537211909=true := by decide +kernel

theorem node169 : check altCol 24 hint 2 19 340997=true := 
  assemble (n:=11) (by decide +kernel) (by decide +kernel)
    (cons node158 (cons node159 (cons node160 (cons node161 (cons node162 (cons node163 (cons node164 (cons node165 (cons node166 (cons node167 (cons node168 (zero _ _))))))))))))

theorem node170 : check altCol 24 hint 2 20 603141=true := by decide +kernel

theorem node171 : check altCol 24 hint 3 17 78853=true := 
  assemble (n:=3) (by decide +kernel) (by decide +kernel)
    (cons node157 (cons node169 (cons node170 (zero _ _))))

theorem node172 : check altCol 24 hint 3 18 144389=true := by decide +kernel

theorem node173 : check altCol 24 hint 4 14 13317=true := 
  assemble (n:=4) (by decide +kernel) (by decide +kernel)
    (cons node155 (cons node156 (cons node171 (cons node172 (zero _ _)))))

theorem node174 : check altCol 24 hint 4 15 21509=true := by decide +kernel

theorem node175 : check altCol 24 hint 2 18 234501=true := by decide +kernel

theorem node176 : check altCol 24 hint 1 20 889861=true := by decide +kernel

theorem node177 : check altCol 24 hint 1 21 1414149=true := by decide +kernel

theorem node178 : check altCol 24 hint 1 22 2462725=true := by decide +kernel

theorem node179 : check altCol 24 hint 1 23 4559877=true := by decide +kernel

#print axioms node179
end W51.SparseSites9
