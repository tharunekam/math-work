import CornerPrefixRowReview
import CatalogInput35

/-! Bounded kernel probes against actual saved input; not the full prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerPrefixProbeReview

theorem saved_row_583 :
    CornerPrefixRowReview.check 285729013 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 582)) = true := by
  decide +kernel
#print axioms saved_row_583

theorem saved_row_1822 :
    CornerPrefixRowReview.check 604496117 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 1821)) = true := by
  decide +kernel
#print axioms saved_row_1822

theorem saved_row_5135 :
    CornerPrefixRowReview.check 923263221 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 5134)) = true := by
  decide +kernel
#print axioms saved_row_5135

end Packing35.CornerPrefixProbeReview
