import LowerBandShared
import LowerBandControl

namespace CapDP.LowerBand.Control
open CapDP.LowerBand

theorem shared_all : Shared.check data 1 0 strip [initial 576 2016]=true := by decide +kernel
theorem shared_removed : Shared.check data 1 0 strip [initial 576 2240]=false := by decide +kernel

end CapDP.LowerBand.Control
