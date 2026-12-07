module
prelude
public import ResidualMomentArithmetic
@[expose] public section
namespace Erdos41.FourMomentResidual5
open ResidualMomentArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem field18769 : witness ⟨137,2,[3,0]⟩ [3801,7177,9914,10591,17017] [5,3992,7655,8965,9114] = true := by decide +kernel
theorem field19321 : witness ⟨139,2,[1,0]⟩ [5236,10110,11521,15380,18572] [63,518,11152,13377,16249] = true := by decide +kernel
end Erdos41.FourMomentResidual5
#print axioms Erdos41.FourMomentResidual5.field19321
