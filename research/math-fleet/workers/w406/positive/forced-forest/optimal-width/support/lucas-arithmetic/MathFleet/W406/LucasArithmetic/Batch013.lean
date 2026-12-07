module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows13 : List Entry := [
  ⟨2441,6,[2,2,2,5,61]⟩,
  ⟨2543,5,[2,31,41]⟩,
  ⟨2549,2,[2,2,7,7,13]⟩,
  ⟨2551,6,[2,3,5,5,17]⟩,
  ⟨2683,2,[2,3,3,149]⟩,
  ⟨2803,2,[2,3,467]⟩,
  ⟨2819,2,[2,1409]⟩,
  ⟨2833,5,[2,2,2,2,3,59]⟩,
  ⟨2927,5,[2,7,11,19]⟩,
  ⟨2957,2,[2,2,739]⟩,
  ⟨2971,10,[2,3,3,3,5,11]⟩,
  ⟨3037,2,[2,2,3,11,23]⟩,
  ⟨3041,3,[2,2,2,2,2,5,19]⟩,
  ⟨3257,3,[2,2,2,11,37]⟩,
  ⟨3307,2,[2,3,19,29]⟩,
  ⟨3323,2,[2,11,151]⟩]

theorem good13 : rows13.all checks = true := by decide +kernel

#print axioms good13
end MathFleet.W406.LucasScalars
