import W51RigidTranslation

namespace W51.RigidBank2
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed3116 : check 32 20 (initial 3116)=true := by decide +kernel
theorem seed148275 : check 32 20 (initial 148275)=true := by decide +kernel
theorem seed537004 : check 32 20 (initial 537004)=true := by decide +kernel
theorem seed586547 : check 32 20 (initial 586547)=true := by decide +kernel
theorem seed674860 : check 32 20 (initial 674860)=true := by decide +kernel
theorem seed979763 : check 32 20 (initial 979763)=true := by decide +kernel

#print axioms seed3116
#print axioms seed148275
#print axioms seed537004
#print axioms seed586547
#print axioms seed674860
#print axioms seed979763
end W51.RigidBank2
