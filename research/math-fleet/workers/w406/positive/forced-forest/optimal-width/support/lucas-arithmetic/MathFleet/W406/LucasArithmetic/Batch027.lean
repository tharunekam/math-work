module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows27 : List Entry := [
  ⟨50263,3,[2,3,8377]⟩,
  ⟨50383,3,[2,3,3,3,3,311]⟩,
  ⟨52321,17,[2,2,2,2,2,3,5,109]⟩,
  ⟨54667,2,[2,3,3,3037]⟩,
  ⟨55903,11,[2,3,7,11,11,11]⟩,
  ⟨57373,2,[2,2,3,7,683]⟩,
  ⟨58193,3,[2,2,2,2,3637]⟩,
  ⟨58411,2,[2,3,3,5,11,59]⟩,
  ⟨59447,5,[2,29723]⟩,
  ⟨60397,5,[2,2,3,7,719]⟩,
  ⟨60821,2,[2,2,5,3041]⟩,
  ⟨62327,5,[2,11,2833]⟩,
  ⟨62939,2,[2,31469]⟩,
  ⟨64453,2,[2,2,3,41,131]⟩,
  ⟨67141,2,[2,2,3,3,5,373]⟩,
  ⟨67189,6,[2,2,3,11,509]⟩]

theorem good27 : rows27.all checks = true := by decide +kernel

#print axioms good27
end MathFleet.W406.LucasScalars
