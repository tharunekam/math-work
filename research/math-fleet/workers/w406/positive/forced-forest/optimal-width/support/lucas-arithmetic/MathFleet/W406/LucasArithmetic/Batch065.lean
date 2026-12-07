module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows65 : List Entry := [
  ⟨35184094183423,6,[2,3,3,3,651557299693]⟩,
  ⟨52574694146047,6,[2,3,3,3,43,1033,21918671]⟩,
  ⟨70368206127103,19,[2,3,3,13,5651,53215153]⟩,
  ⟨70368542818303,3,[2,3,197,59533454161]⟩,
  ⟨281474439839743,5,[2,3,37,324101,3912061]⟩]

theorem good65 : rows65.all checks = true := by decide +kernel

#print axioms good65
end MathFleet.W406.LucasScalars
