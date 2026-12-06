import W51RigidTranslation

namespace W51.RigidBank4
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed3667 : check 32 20 (initial 3667)=true := by decide +kernel
theorem seed69203 : check 32 20 (initial 69203)=true := by decide +kernel
theorem seed166956 : check 32 20 (initial 166956)=true := by decide +kernel
theorem seed357171 : check 32 20 (initial 357171)=true := by decide +kernel
theorem seed448556 : check 32 20 (initial 448556)=true := by decide +kernel
theorem seed789548 : check 32 20 (initial 789548)=true := by decide +kernel
theorem seed1019475 : check 32 20 (initial 1019475)=true := by decide +kernel

#print axioms seed3667
#print axioms seed69203
#print axioms seed166956
#print axioms seed357171
#print axioms seed448556
#print axioms seed789548
#print axioms seed1019475
end W51.RigidBank4
