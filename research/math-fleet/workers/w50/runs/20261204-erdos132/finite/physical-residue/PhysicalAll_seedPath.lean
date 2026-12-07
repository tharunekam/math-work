import PhysicalDirect_seedPath_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.PhysicalMinorCertificate

theorem all_seedPath_0 (k : Nat) (hk : k<128) :
    ∃w,check catalogue ((seed false) k) w=true := by
  exact covered_seedPath_0_0 (by omega) (by omega)


end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.all_seedPath_0
