module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows3 : List Entry := [
  ⟨229,6,[2,2,3,19]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨239,7,[2,7,17]⟩,
  ⟨241,7,[2,2,2,2,3,5]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨269,2,[2,2,67]⟩,
  ⟨271,6,[2,3,3,3,5]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨311,17,[2,5,31]⟩,
  ⟨313,10,[2,2,2,3,13]⟩]

theorem good3 : rows3.all checks = true := by decide +kernel

#print axioms good3
end MathFleet.W406.LucasScalars
