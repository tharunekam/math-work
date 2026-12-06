import W51RigidTranslation

namespace W51.RigidBank7
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed62259 : check 32 20 (initial 62259)=true := by decide +kernel
theorem seed200275 : check 32 20 (initial 200275)=true := by decide +kernel
theorem seed281644 : check 32 20 (initial 281644)=true := by decide +kernel
theorem seed522284 : check 32 20 (initial 522284)=true := by decide +kernel
theorem seed527955 : check 32 20 (initial 527955)=true := by decide +kernel
theorem seed986707 : check 32 20 (initial 986707)=true := by decide +kernel

#print axioms seed62259
#print axioms seed200275
#print axioms seed281644
#print axioms seed522284
#print axioms seed527955
#print axioms seed986707
end W51.RigidBank7
