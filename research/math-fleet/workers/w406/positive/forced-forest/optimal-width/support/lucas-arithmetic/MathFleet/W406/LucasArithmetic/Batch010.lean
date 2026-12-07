module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows10 : List Entry := [
  ⟨1291,2,[2,3,5,43]⟩,
  ⟨1307,2,[2,653]⟩,
  ⟨1319,13,[2,659]⟩,
  ⟨1321,13,[2,2,2,3,5,11]⟩,
  ⟨1327,3,[2,3,13,17]⟩,
  ⟨1409,3,[2,2,2,2,2,2,2,11]⟩,
  ⟨1429,6,[2,2,3,7,17]⟩,
  ⟨1433,3,[2,2,2,179]⟩,
  ⟨1447,3,[2,3,241]⟩,
  ⟨1471,6,[2,3,5,7,7]⟩,
  ⟨1481,3,[2,2,2,5,37]⟩,
  ⟨1483,2,[2,3,13,19]⟩,
  ⟨1489,14,[2,2,2,2,3,31]⟩,
  ⟨1511,11,[2,5,151]⟩,
  ⟨1531,2,[2,3,3,5,17]⟩,
  ⟨1549,2,[2,2,3,3,43]⟩]

theorem good10 : rows10.all checks = true := by decide +kernel

#print axioms good10
end MathFleet.W406.LucasScalars
