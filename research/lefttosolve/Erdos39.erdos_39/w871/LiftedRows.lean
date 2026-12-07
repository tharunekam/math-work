prelude
import LiftedDyadicPlacement
import JointLiftScales

namespace Erdos39.LiftedRows

/-- Fifty-two simultaneous lists of actual natural numbers, at all dyadic scales
from 72 through 123. Each positive within-row gap exceeds the earlier diameter
and identifies its row and its ordered pair of endpoints throughout the family. -/
theorem family : LiftedDyadicPlacement.HasRows :=
  LiftedDyadicPlacement.from_physical JointLiftScales.family

end Erdos39.LiftedRows
