module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows21 : List Entry := [
  ⟨13997,2,[2,2,3499]⟩,
  ⟨14149,6,[2,2,3,3,3,131]⟩,
  ⟨14389,2,[2,2,3,11,109]⟩,
  ⟨14411,2,[2,5,11,131]⟩,
  ⟨14437,5,[2,2,3,3,401]⟩,
  ⟨14713,5,[2,2,2,3,613]⟩,
  ⟨14957,2,[2,2,3739]⟩,
  ⟨15149,2,[2,2,7,541]⟩,
  ⟨15377,3,[2,2,2,2,31,31]⟩,
  ⟨15493,5,[2,2,3,1291]⟩,
  ⟨15583,5,[2,3,7,7,53]⟩,
  ⟨15607,3,[2,3,3,3,17,17]⟩,
  ⟨16361,3,[2,2,2,5,409]⟩,
  ⟨16381,2,[2,2,3,3,5,7,13]⟩,
  ⟨16547,2,[2,8273]⟩,
  ⟨16607,5,[2,19,19,23]⟩]

theorem good21 : rows21.all checks = true := by decide +kernel

#print axioms good21
end MathFleet.W406.LucasScalars
