module
prelude
public import ResidualMomentArithmetic
@[expose] public section
namespace Erdos41.FourMomentResidual3
open ResidualMomentArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem field5041 : witness ⟨71,2,[1,0]⟩ [652,3826,4472,4871,4920] [12,1000,3091,4520,5006] = true := by decide +kernel
theorem field73 : witness ⟨73,1,[0]⟩ [1,29,55,68,70] [10,13,14,18,22] = true := by decide +kernel
theorem field5329 : witness ⟨73,2,[5,0]⟩ [1093,1798,3583,5226,5252] [28,1230,2182,3743,4440] = true := by decide +kernel
theorem field79 : witness ⟨79,1,[0]⟩ [4,11,34,60,77] [8,10,47,51,70] = true := by decide +kernel
theorem field6241 : witness ⟨79,2,[1,0]⟩ [328,1994,2276,4512,4578] [18,590,1221,1585,3954] = true := by decide +kernel
theorem field83 : witness ⟨83,1,[0]⟩ [2,21,39,57,65] [3,20,31,50,80] = true := by decide +kernel
theorem field6889 : witness ⟨83,2,[1,0]⟩ [72,3438,4242,4961,6357] [22,1091,1656,2761,6568] = true := by decide +kernel
theorem field89 : witness ⟨89,1,[0]⟩ [11,28,46,72,81] [2,17,61,74,84] = true := by decide +kernel
theorem field7921 : witness ⟨89,2,[3,0]⟩ [1660,3455,3497,3692,7343] [5,2175,2451,3063,3943] = true := by decide +kernel
theorem field97 : witness ⟨97,1,[0]⟩ [7,22,28,78,87] [19,23,45,53,82] = true := by decide +kernel
theorem field9409 : witness ⟨97,2,[5,0]⟩ [589,2503,5870,7558,8975] [10,909,2738,3686,8549] = true := by decide +kernel
theorem field101 : witness ⟨101,1,[0]⟩ [12,15,31,39,87] [2,22,36,36,88] = true := by decide +kernel
end Erdos41.FourMomentResidual3
#print axioms Erdos41.FourMomentResidual3.field101
