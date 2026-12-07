module
prelude
public import ResidualMomentArithmetic
@[expose] public section
namespace Erdos41.FourMomentResidual1
open ResidualMomentArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem field361 : witness ⟨19,2,[1,0]⟩ [94,113,131,155,333] [0,56,200,233,318] = true := by decide +kernel
theorem field23 : witness ⟨23,1,[0]⟩ [11,12,12,17,21] [2,2,8,19,19] = true := by decide +kernel
theorem field529 : witness ⟨23,2,[1,0]⟩ [165,185,256,297,405] [55,69,308,419,457] = true := by decide +kernel
theorem field29 : witness ⟨29,1,[0]⟩ [0,8,11,20,24] [6,7,14,18,18] = true := by decide +kernel
theorem field841 : witness ⟨29,2,[2,0]⟩ [21,70,375,695,814] [20,147,220,259,488] = true := by decide +kernel
theorem field31 : witness ⟨31,1,[0]⟩ [4,13,18,23,24] [2,2,19,29,30] = true := by decide +kernel
theorem field961 : witness ⟨31,2,[1,0]⟩ [182,474,504,771,819] [12,572,623,663,849] = true := by decide +kernel
theorem field37 : witness ⟨37,1,[0]⟩ [3,16,28,29,36] [4,14,14,17,26] = true := by decide +kernel
theorem field1369 : witness ⟨37,2,[2,0]⟩ [267,489,644,867,1157] [22,46,258,803,963] = true := by decide +kernel
theorem field41 : witness ⟨41,1,[0]⟩ [4,18,20,22,33] [2,14,25,27,29] = true := by decide +kernel
theorem field1681 : witness ⟨41,2,[3,0]⟩ [307,686,832,1624,1658] [18,727,1177,1581,1604] = true := by decide +kernel
theorem field43 : witness ⟨43,1,[0]⟩ [2,23,27,31,40] [8,18,28,32,37] = true := by decide +kernel
end Erdos41.FourMomentResidual1
#print axioms Erdos41.FourMomentResidual1.field43
