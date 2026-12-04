import CornerDenseDoubleReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.CornerSavedBlockerReview

/-- Compare the original signed list with a row-major dense clause; its
    literal-set semantics follow from the generic region enumeration proof. -/
theorem saved_double2_match :
    (savedRows[doubleRow 2]!).toFinset = literalSet (.double 2) := by
  have ordered : savedRows[doubleRow 2]! = denseExactClause (doublePattern 2) := by
    decide +kernel
  rw [ordered]
  exact denseExactClause_set (doublePattern 2) (doublePattern_inside 2)

#print axioms saved_double2_match
end Packing35.CornerSavedBlockerReview
