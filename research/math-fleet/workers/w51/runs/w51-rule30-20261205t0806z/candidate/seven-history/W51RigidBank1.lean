import W51RigidTranslation

namespace W51.RigidBank1
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed44 : check 32 20 (initial 44)=true := by decide +kernel
theorem seed28243 : check 32 20 (initial 28243)=true := by decide +kernel
theorem seed650835 : check 32 20 (initial 650835)=true := by decide +kernel
theorem seed881459 : check 32 20 (initial 881459)=true := by decide +kernel
theorem seed1012531 : check 32 20 (initial 1012531)=true := by decide +kernel
theorem seed1046572 : check 32 20 (initial 1046572)=true := by decide +kernel

#print axioms seed44
#print axioms seed28243
#print axioms seed650835
#print axioms seed881459
#print axioms seed1012531
#print axioms seed1046572
end W51.RigidBank1
