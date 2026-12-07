module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows1 : List Entry := [
  ⟨61,2,[2,2,3,5]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨101,2,[2,2,5,5]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨137,3,[2,2,2,17]⟩]

theorem good1 : rows1.all checks = true := by decide +kernel

#print axioms good1
end MathFleet.W406.LucasScalars
