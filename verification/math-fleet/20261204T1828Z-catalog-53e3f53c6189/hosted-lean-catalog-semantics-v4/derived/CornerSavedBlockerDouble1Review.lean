import CornerDenseDoubleReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerSavedBlockerReview

/-- Compare the original signed list with a row-major dense clause; its
    literal-set semantics follow from the generic region enumeration proof. -/
theorem saved_double1_match :
    (savedRows[doubleRow 1]!).toFinset = literalSet (.double 1) := by
  have ordered : savedRows[doubleRow 1]! = denseExactClause (doublePattern 1) := by
    decide +kernel
  rw [ordered]
  exact denseExactClause_set (doublePattern 1) (doublePattern_inside 1)

#print axioms saved_double1_match
end Packing35.CornerSavedBlockerReview
