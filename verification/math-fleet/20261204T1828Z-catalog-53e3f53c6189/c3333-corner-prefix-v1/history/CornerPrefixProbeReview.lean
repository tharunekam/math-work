import CornerPrefixRowReview
import CatalogInput35

/-! Bounded kernel probes against actual saved input; not the full prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerPrefixProbeReview

theorem saved_row_1 :
    CornerPrefixRowReview.check 0 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 0)) = true := by
  decide +kernel
#print axioms saved_row_1

theorem saved_row_2 :
    CornerPrefixRowReview.check 8193 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 1)) = true := by
  decide +kernel
#print axioms saved_row_2

theorem saved_row_3 :
    CornerPrefixRowReview.check 16385 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 2)) = true := by
  decide +kernel
#print axioms saved_row_3

theorem saved_row_4 :
    CornerPrefixRowReview.check 2 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 3)) = true := by
  decide +kernel
#print axioms saved_row_4

theorem saved_row_5 :
    CornerPrefixRowReview.check 16389 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 4)) = true := by
  decide +kernel
#print axioms saved_row_5

theorem saved_row_6 :
    CornerPrefixRowReview.check 6 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 5)) = true := by
  decide +kernel
#print axioms saved_row_6

theorem saved_row_7 :
    CornerPrefixRowReview.check 10 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 6)) = true := by
  decide +kernel
#print axioms saved_row_7

theorem saved_row_8 :
    CornerPrefixRowReview.check 16777220 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 7)) = true := by
  decide +kernel
#print axioms saved_row_8

theorem saved_row_9 :
    CornerPrefixRowReview.check 16785409 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 8)) = true := by
  decide +kernel
#print axioms saved_row_9

theorem saved_row_10 :
    CornerPrefixRowReview.check 16809985 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 9)) = true := by
  decide +kernel
#print axioms saved_row_10

theorem saved_row_11 :
    CornerPrefixRowReview.check 16818177 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 10)) = true := by
  decide +kernel
#print axioms saved_row_11

theorem saved_row_12 :
    CornerPrefixRowReview.check 16826369 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 11)) = true := by
  decide +kernel
#print axioms saved_row_12

theorem saved_row_13 :
    CornerPrefixRowReview.check 16785410 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 12)) = true := by
  decide +kernel
#print axioms saved_row_13

theorem saved_row_14 :
    CornerPrefixRowReview.check 16809989 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 13)) = true := by
  decide +kernel
#print axioms saved_row_14

theorem saved_row_15 :
    CornerPrefixRowReview.check 16818181 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 14)) = true := by
  decide +kernel
#print axioms saved_row_15

theorem saved_row_16 :
    CornerPrefixRowReview.check 16826373 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 15)) = true := by
  decide +kernel
#print axioms saved_row_16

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

theorem saved_row_53837 :
    CornerPrefixRowReview.check 6032429549 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 53836)) = true := by
  decide +kernel
#print axioms saved_row_53837

theorem saved_row_53838 :
    CornerPrefixRowReview.check 6032454125 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 53837)) = true := by
  decide +kernel
#print axioms saved_row_53838

theorem saved_row_53839 :
    CornerPrefixRowReview.check 6032454129 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 53838)) = true := by
  decide +kernel
#print axioms saved_row_53839

theorem saved_row_53840 :
    CornerPrefixRowReview.check 6049231353 (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get 53839)) = true := by
  decide +kernel
#print axioms saved_row_53840

end Packing35.CornerPrefixProbeReview
