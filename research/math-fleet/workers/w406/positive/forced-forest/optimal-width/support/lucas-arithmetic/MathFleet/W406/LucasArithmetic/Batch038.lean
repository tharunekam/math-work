module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows38 : List Entry := [
  ⟨2964839,11,[2,23,64453]⟩,
  ⟨2971183,13,[2,3,19,67,389]⟩,
  ⟨3068479,6,[2,3,3,7,7,7,7,71]⟩,
  ⟨3071113,7,[2,2,2,3,11,11633]⟩,
  ⟨3077717,2,[2,2,769429]⟩,
  ⟨3272197,2,[2,2,3,272683]⟩,
  ⟨3348481,7,[2,2,2,2,2,2,2,2,2,2,2,3,5,109]⟩,
  ⟨3380999,13,[2,569,2971]⟩,
  ⟨3405823,5,[2,3,7,83,977]⟩,
  ⟨3411367,3,[2,3,7,81223]⟩,
  ⟨3423419,2,[2,41,83,503]⟩,
  ⟨3612457,10,[2,2,2,3,3,131,383]⟩,
  ⟨3650929,19,[2,2,2,2,3,23,3307]⟩,
  ⟨3912061,7,[2,2,3,5,113,577]⟩,
  ⟨3995647,3,[2,3,17,43,911]⟩,
  ⟨4194271,6,[2,3,3,5,29,1607]⟩]

theorem good38 : rows38.all checks = true := by decide +kernel

#print axioms good38
end MathFleet.W406.LucasScalars
