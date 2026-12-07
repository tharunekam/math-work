module
prelude
public import ResidualMomentArithmetic
@[expose] public section
namespace Erdos41.FourMomentResidual0
open ResidualMomentArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem field49 : witness ⟨7,2,[1,0]⟩ [2,15,18,23,33] [6,14,37,38,45] = true := by decide +kernel
theorem field343 : witness ⟨7,3,[2,0,0]⟩ [7,81,206,276,313] [1,16,55,119,300] = true := by decide +kernel
theorem field2401 : witness ⟨7,4,[1,1,0,0]⟩ [123,408,1118,1233,1990] [18,343,1304,1478,1673] = true := by decide +kernel
theorem field11 : witness ⟨11,1,[0]⟩ [0,1,2,4,7] [3,6,8,9,10] = true := by decide +kernel
theorem field121 : witness ⟨11,2,[1,0]⟩ [11,19,43,53,116] [5,16,46,46,118] = true := by decide +kernel
theorem field14641 : witness ⟨11,4,[2,1,0,0]⟩ [153,3778,9394,9651,10220] [20,4819,5118,10873,12366] = true := by decide +kernel
theorem field13 : witness ⟨13,1,[0]⟩ [3,3,3,9,12] [5,7,10,10,11] = true := by decide +kernel
theorem field169 : witness ⟨13,2,[2,0]⟩ [2,31,35,152,162] [43,67,83,84,92] = true := by decide +kernel
theorem field17 : witness ⟨17,1,[0]⟩ [2,3,6,9,15] [0,1,10,12,12] = true := by decide +kernel
theorem field289 : witness ⟨17,2,[3,0]⟩ [19,67,187,259,270] [42,81,88,104,198] = true := by decide +kernel
theorem field19 : witness ⟨19,1,[0]⟩ [0,0,0,7,15] [5,5,5,9,17] = true := by decide +kernel
end Erdos41.FourMomentResidual0
#print axioms Erdos41.FourMomentResidual0.field19
