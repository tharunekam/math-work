import W51SponsorInterfaceSearch

/-! Sharp first failures by initial interface count in a black-start
alternating physical cone. Each second conjunct preserves the previous
horizon as an attainable one. -/
namespace W51.SponsorInterfaceSmall

open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled (altCol)
open W51.SponsorInterfaceSearch (frontier)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem budget0 : frontier altCol 0 2=[] ∧ frontier altCol 0 1≠[] := by decide +kernel

theorem budget1 : frontier altCol 1 3=[] ∧ frontier altCol 1 2≠[] := by decide +kernel

theorem budget2 : frontier altCol 2 8=[] ∧ frontier altCol 2 7≠[] := by decide +kernel

theorem budget3 : frontier altCol 3 9=[] ∧ frontier altCol 3 8≠[] := by decide +kernel

theorem budget4 : frontier altCol 4 11=[] ∧ frontier altCol 4 10≠[] := by decide +kernel

#print axioms budget0
#print axioms budget1
#print axioms budget2
#print axioms budget3
#print axioms budget4
end W51.SponsorInterfaceSmall
