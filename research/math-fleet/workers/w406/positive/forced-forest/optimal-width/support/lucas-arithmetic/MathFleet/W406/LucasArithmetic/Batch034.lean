module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows34 : List Entry := [
  ⟨561079,3,[2,3,3,7,61,73]⟩,
  ⟨566911,3,[2,3,3,5,6299]⟩,
  ⟨579583,5,[2,3,3,3,10733]⟩,
  ⟨602047,5,[2,3,3,3,11149]⟩,
  ⟨604339,3,[2,3,7,14389]⟩,
  ⟨659011,13,[2,3,5,11,1997]⟩,
  ⟨675539,2,[2,53,6373]⟩,
  ⟨699007,5,[2,3,7,11,17,89]⟩,
  ⟨756227,2,[2,103,3671]⟩,
  ⟨769429,2,[2,2,3,3,11,29,67]⟩,
  ⟨770047,29,[2,3,128341]⟩,
  ⟨772903,3,[2,3,3,3,3,13,367]⟩,
  ⟨781567,21,[2,3,130261]⟩,
  ⟨783487,3,[2,3,3,3,11,1319]⟩,
  ⟨784841,3,[2,2,2,5,7,2803]⟩,
  ⟨827969,3,[2,2,2,2,2,2,17,761]⟩]

theorem good34 : rows34.all checks = true := by decide +kernel

#print axioms good34
end MathFleet.W406.LucasScalars
