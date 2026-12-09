import CompactCloudTriple
import CompactTripleInclusions000
import CompactTripleInclusions008
import SevenExtraDenyUpper018
import SevenDirectWordIndex
import CompactClassR00Board

namespace Erdos132.SmallThirteen
open Erdos132.PackedSubword (Realizes rejects_larger)
open Erdos132.SevenPinGeometry (observerWord)
open Erdos132.CompactObservers.Class0 (board)

theorem forbidden0 : ¬Realizes 10 5 (observerWord 10 (Erdos132.SevenNormalization.word7 0)
    5202 16702 25642 2 4 4) := by
  have large : observerWord 10 (Erdos132.SevenNormalization.word7 0) 5202 16702 25642 2 4 4=24682497372892673537566124031941745836032 := by decide
  rw [large]
  exact rejects_larger Erdos132.CompactMetric.blocked2 Erdos132.SixPinExcluded.deny11162

theorem forbidden1 : ¬Realizes 10 5 (observerWord 10 (Erdos132.SevenNormalization.word7 0)
    5852 16852 28772 2 3 3) := by
  have large : observerWord 10 (Erdos132.SevenNormalization.word7 0) 5852 16852 28772 2 3 3=18557435537582462839946284021622243852288 := by decide
  rw [large]
  exact rejects_larger Erdos132.CompactMetric.blocked10 Erdos132.SixPinExcluded.deny11162

end Erdos132.SmallThirteen
#print axioms Erdos132.SmallThirteen.forbidden0
#print axioms Erdos132.SmallThirteen.forbidden1
