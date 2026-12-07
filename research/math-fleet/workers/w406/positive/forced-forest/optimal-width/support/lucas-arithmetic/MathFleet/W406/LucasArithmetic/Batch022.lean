module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows22 : List Entry := [
  ⟨16657,5,[2,2,2,2,3,347]⟩,
  ⟨16661,10,[2,2,5,7,7,17]⟩,
  ⟨16981,2,[2,2,3,5,283]⟩,
  ⟨17443,2,[2,3,3,3,17,19]⟩,
  ⟨17827,2,[2,3,2971]⟩,
  ⟨17863,6,[2,3,13,229]⟩,
  ⟨18521,3,[2,2,2,5,463]⟩,
  ⟨18701,2,[2,2,5,5,11,17]⟩,
  ⟨18713,3,[2,2,2,2339]⟩,
  ⟨18911,14,[2,5,31,61]⟩,
  ⟨19001,3,[2,2,2,5,5,5,19]⟩,
  ⟨19163,2,[2,11,13,67]⟩,
  ⟨19469,2,[2,2,31,157]⟩,
  ⟨19543,3,[2,3,3257]⟩,
  ⟨19571,2,[2,5,19,103]⟩,
  ⟨19997,2,[2,2,4999]⟩]

theorem good22 : rows22.all checks = true := by decide +kernel

#print axioms good22
end MathFleet.W406.LucasScalars
