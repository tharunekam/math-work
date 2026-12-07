module
prelude
public import ResidualMomentArithmetic
@[expose] public section
namespace Erdos41.FourMomentResidual4
open ResidualMomentArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem field10201 : witness ⟨101,2,[2,0]⟩ [881,2049,3240,4498,9369] [25,5619,7812,8043,8739] = true := by decide +kernel
theorem field103 : witness ⟨103,1,[0]⟩ [16,33,50,96,100] [7,36,69,90,93] = true := by decide +kernel
theorem field10609 : witness ⟨103,2,[1,0]⟩ [896,1684,9233,10283,10593] [6,5227,8173,8734,10446] = true := by decide +kernel
theorem field107 : witness ⟨107,1,[0]⟩ [26,30,42,60,84] [2,6,49,82,103] = true := by decide +kernel
theorem field11449 : witness ⟨107,2,[1,0]⟩ [773,3237,4570,4604,10955] [9,1088,5896,7688,9458] = true := by decide +kernel
theorem field109 : witness ⟨109,1,[0]⟩ [17,37,69,75,92] [0,13,44,45,79] = true := by decide +kernel
theorem field11881 : witness ⟨109,2,[2,0]⟩ [3658,5446,5771,6914,7859] [20,1500,2716,6212,7319] = true := by decide +kernel
theorem field113 : witness ⟨113,1,[0]⟩ [10,12,71,103,111] [18,37,54,90,108] = true := by decide +kernel
theorem field12769 : witness ⟨113,2,[3,0]⟩ [4613,6958,9535,10660,11496] [13,2384,2857,12317,12696] = true := by decide +kernel
theorem field127 : witness ⟨127,1,[0]⟩ [2,3,19,27,81] [49,60,71,80,126] = true := by decide +kernel
theorem field16129 : witness ⟨127,2,[1,0]⟩ [862,2775,7513,12098,12338] [15,6632,7742,10420,10777] = true := by decide +kernel
theorem field17161 : witness ⟨131,2,[1,0]⟩ [3268,4349,7964,9538,13241] [2,11318,14101,14715,15254] = true := by decide +kernel
end Erdos41.FourMomentResidual4
#print axioms Erdos41.FourMomentResidual4.field17161
