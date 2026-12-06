import W51RigidTranslation

namespace W51.RigidBank6
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed455475 : check 32 20 (initial 455475)=true := by decide +kernel
theorem seed462419 : check 32 20 (initial 462419)=true := by decide +kernel
theorem seed672563 : check 32 20 (initial 672563)=true := by decide +kernel
theorem seed724563 : check 32 20 (initial 724563)=true := by decide +kernel
theorem seed978515 : check 32 20 (initial 978515)=true := by decide +kernel
theorem seed1018924 : check 32 20 (initial 1018924)=true := by decide +kernel

#print axioms seed455475
#print axioms seed462419
#print axioms seed672563
#print axioms seed724563
#print axioms seed978515
#print axioms seed1018924
end W51.RigidBank6
