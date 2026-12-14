import E128Session1a4f.Numeric.Full
import E128Session1a4f.NumericBridge

/-! First literal-core donor at the full independent-set threshold 2/5.
Session sess-20261214-0603-1a4f.
Acceptance is tracked by the separate strict compiler and kernel receipts. -/

set_option autoImplicit false

namespace E128Session1a4f

theorem d0_literal_core_two_fifths_1a4f :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) :=
  Domain.sparseOn_of_numeric_tree Numeric.Full.tree Numeric.Full.tree_checked

end E128Session1a4f
