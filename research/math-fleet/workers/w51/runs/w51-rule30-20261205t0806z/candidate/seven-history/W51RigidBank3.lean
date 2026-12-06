import W51RigidTranslation

namespace W51.RigidBank3
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed150572 : check 32 20 (initial 150572)=true := by decide +kernel
theorem seed279347 : check 32 20 (initial 279347)=true := by decide +kernel
theorem seed412716 : check 32 20 (initial 412716)=true := by decide +kernel
theorem seed494636 : check 32 20 (initial 494636)=true := by decide +kernel
theorem seed822316 : check 32 20 (initial 822316)=true := by decide +kernel
theorem seed953388 : check 32 20 (initial 953388)=true := by decide +kernel

#print axioms seed150572
#print axioms seed279347
#print axioms seed412716
#print axioms seed494636
#print axioms seed822316
#print axioms seed953388
end W51.RigidBank3
