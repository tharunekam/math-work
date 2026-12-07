module
prelude
public import ResidualMomentArithmetic
@[expose] public section
namespace Erdos41.FourMomentResidual2
open ResidualMomentArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem field1849 : witness ⟨43,2,[1,0]⟩ [32,57,692,742,1356] [1,174,1300,1425,1785] = true := by decide +kernel
theorem field47 : witness ⟨47,1,[0]⟩ [4,16,22,32,33] [2,8,20,38,39] = true := by decide +kernel
theorem field2209 : witness ⟨47,2,[1,0]⟩ [112,1220,1559,1594,2158] [66,92,600,1707,1969] = true := by decide +kernel
theorem field53 : witness ⟨53,1,[0]⟩ [4,14,17,26,31] [10,21,22,44,48] = true := by decide +kernel
theorem field2809 : witness ⟨53,2,[2,0]⟩ [295,553,1602,1742,2098] [20,901,1054,1710,2552] = true := by decide +kernel
theorem field59 : witness ⟨59,1,[0]⟩ [16,18,23,38,52] [4,21,34,42,46] = true := by decide +kernel
theorem field3481 : witness ⟨59,2,[1,0]⟩ [165,1607,2310,2652,2828] [31,1507,1713,3081,3171] = true := by decide +kernel
theorem field61 : witness ⟨61,1,[0]⟩ [7,19,34,36,44] [1,13,32,38,56] = true := by decide +kernel
theorem field3721 : witness ⟨61,2,[2,0]⟩ [1214,1613,2613,2862,3278] [12,634,1148,2454,3489] = true := by decide +kernel
theorem field67 : witness ⟨67,1,[0]⟩ [11,21,29,46,66] [2,2,17,40,45] = true := by decide +kernel
theorem field4489 : witness ⟨67,2,[1,0]⟩ [1812,3078,3190,3636,3954] [1,378,979,2288,3046] = true := by decide +kernel
theorem field71 : witness ⟨71,1,[0]⟩ [2,9,10,41,46] [17,48,50,67,68] = true := by decide +kernel
end Erdos41.FourMomentResidual2
#print axioms Erdos41.FourMomentResidual2.field71
