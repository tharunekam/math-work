module

public import FourMFactorCheck
public import CorePrefix
set_option maxRecDepth 50000
set_option maxHeartbeats 0
@[expose] public section
namespace A154258.Bits.Cert4004000.Basis.WindowPremises
theorem no_zero : P.testBit 0 = false := by decide +kernel
theorem no_one : P.testBit 1 = false := by decide +kernel
theorem no_two : P.testBit 2 = false := by decide +kernel
theorem cut : 4004000 < (2001:Nat)^2 := by decide
theorem eligible : rows.all Core.rowTest = true := by decide +kernel
#print axioms eligible
end A154258.Bits.Cert4004000.Basis.WindowPremises
