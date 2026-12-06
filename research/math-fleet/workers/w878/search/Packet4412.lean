import PackedCert

namespace Cage70.Checker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def packet4412Witness (_ : Nat) : ModelWitness := defaultWitness
def packet4412C0 : Cert := (decodeCert packet4412Witness noRef 7 0x430043002100220020002100220e6713090e8217ed22fd26ae).1
def packet4412Edges : List (ℕ × ℕ) := [(31, 33), (31, 34), (32, 31), (32, 32), (33, 31), (34, 31)]
def packet4412Absent : List (ℕ × ℕ) := [(31, 31), (31, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]
theorem packet4412_checked (b c : Models) :
    checkFrom b c packet4412C0 packet4412Edges packet4412Absent = true := by
  rfl

end Cage70.Checker
