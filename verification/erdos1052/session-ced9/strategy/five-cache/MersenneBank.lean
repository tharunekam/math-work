import FiveBaseCache
namespace E1052H3Ced9.FiveBaseCache
def mersenne : Cache := ⟨101, 0x200000020000000800a20a1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem mersenne_checked : checked mersenne = true := by decide +kernel
#print axioms mersenne_checked
end E1052H3Ced9.FiveBaseCache
