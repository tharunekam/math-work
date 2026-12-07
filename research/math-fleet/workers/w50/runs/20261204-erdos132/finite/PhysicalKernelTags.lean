import PhysicalMinorWitness
namespace Erdos132.PhysicalMinorCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem kernel_tag_0 : check catalogue (seed true 1) 508400=true := by decide +kernel
theorem kernel_tag_1 : check catalogue (seed false 15) 121=true := by decide +kernel
theorem kernel_tag_2 : check catalogue (seed false 42) 172114=true := by decide +kernel
theorem kernel_tag_3 : check catalogue (extend catalogue[5]![0]! 16) 114955=true := by decide +kernel
theorem kernel_tag_4 : check catalogue (extend catalogue[6]![0]! 0) 3400852=true := by decide +kernel
theorem kernel_tag_5 : check catalogue (seed false 0) 4637=true := by decide +kernel
end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.kernel_tag_0
#print axioms Erdos132.PhysicalMinorCertificate.kernel_tag_1
#print axioms Erdos132.PhysicalMinorCertificate.kernel_tag_2
#print axioms Erdos132.PhysicalMinorCertificate.kernel_tag_3
#print axioms Erdos132.PhysicalMinorCertificate.kernel_tag_4
#print axioms Erdos132.PhysicalMinorCertificate.kernel_tag_5
