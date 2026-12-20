import E19PrunedH3Registered
import E19PrunedLowRanks
import E19PrunedMiddle
import E19FinishedNine
import E19TerminalCoverage

namespace E19AllPrunedH3

theorem classified : ∀ rows, E19CensusOrder.Geometry rows → E19PaletteTransport.Classified rows :=
  E19PrunedH3Assembly.all_geometry E19PrunedLowRanks.six E19PrunedLowRanks.seven
    E19PrunedMiddle.eight E19PrunedMiddle.nine
    (E19TerminalCoverage.ten E19PrunedMiddle.nine_alternative E19FinishedNine.finished)
    (E19TerminalCoverage.eleven E19PrunedMiddle.nine_alternative E19FinishedNine.finished)

theorem registered : E19RegisteredPalette.H3 := E19RegisteredPalette.classified_H3 classified

end E19AllPrunedH3
#print axioms E19AllPrunedH3.classified
#print axioms E19AllPrunedH3.registered
