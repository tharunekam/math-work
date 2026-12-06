import PackedCert

namespace Cage70.Checker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def packet4414Witness (_ : Nat) : ModelWitness := defaultWitness
def packet4414C0 : Cert := (decodeCert packet4414Witness noRef 5 0x2100220020002100220e6713090e8217ed).1
def packet4414Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 31), (32, 32), (33, 31), (34, 31)]
def packet4414Absent : List (ℕ × ℕ) := [(31, 31), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]
theorem packet4414_checked (b c : Models) :
    checkFrom b c packet4414C0 packet4414Edges packet4414Absent = true := by
  rfl

end Cage70.Checker
