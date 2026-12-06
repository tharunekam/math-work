import W51RigidTranslation

namespace W51.RigidBank5
open W51.RigidTranslation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seed192083 : check 32 20 (initial 192083)=true := by decide +kernel
theorem seed527404 : check 32 20 (initial 527404)=true := by decide +kernel
theorem seed752044 : check 32 20 (initial 752044)=true := by decide +kernel
theorem seed770867 : check 32 20 (initial 770867)=true := by decide +kernel
theorem seed783155 : check 32 20 (initial 783155)=true := by decide +kernel
theorem seed803635 : check 32 20 (initial 803635)=true := by decide +kernel
theorem seed855635 : check 32 20 (initial 855635)=true := by decide +kernel

#print axioms seed192083
#print axioms seed527404
#print axioms seed752044
#print axioms seed770867
#print axioms seed783155
#print axioms seed803635
#print axioms seed855635
end W51.RigidBank5
