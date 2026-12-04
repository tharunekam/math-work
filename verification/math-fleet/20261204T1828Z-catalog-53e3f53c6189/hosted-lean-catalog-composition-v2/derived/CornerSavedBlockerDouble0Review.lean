import CornerDenseDoubleReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerSavedBlockerReview

/-- Compare the original signed list with a row-major dense clause; its
    literal-set semantics follow from the generic region enumeration proof. -/
theorem saved_double0_match :
    (savedRows[doubleRow 0]!).toFinset = literalSet (.double 0) := by
  have ordered : savedRows[doubleRow 0]! = denseExactClause (doublePattern 0) := by
    decide +kernel
  rw [ordered]
  exact denseExactClause_set (doublePattern 0) (doublePattern_inside 0)

#print axioms saved_double0_match
end Packing35.CornerSavedBlockerReview
