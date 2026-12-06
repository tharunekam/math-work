import PackedCert

namespace Cage70.Checker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def packet4382Witness (_ : Nat) : ModelWitness := defaultWitness
def packet4382C0 : Cert := (decodeCert packet4382Witness noRef 3 0x20002100220e5f17ca).1
def packet4382Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 31), (33, 31), (34, 31)]
def packet4382Absent : List (ℕ × ℕ) := [(31, 31), (32, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]
theorem packet4382_checked (b c : Models) :
    checkFrom b c packet4382C0 packet4382Edges packet4382Absent = true := by
  rfl

end Cage70.Checker
