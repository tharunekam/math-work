import W51RigidTranslation

namespace W51.RigidBank0
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed95027 : check 32 20 (initial 95027)=true := by decide +kernel
theorem seed443187 : check 32 20 (initial 443187)=true := by decide +kernel
theorem seed756780 : check 32 20 (initial 756780)=true := by decide +kernel
theorem seed937004 : check 32 20 (initial 937004)=true := by decide +kernel

#print axioms seed95027
#print axioms seed443187
#print axioms seed756780
#print axioms seed937004
end W51.RigidBank0
