module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows17 : List Entry := [
  ⟨6359,13,[2,11,17,17]⟩,
  ⟨6373,2,[2,2,3,3,3,59]⟩,
  ⟨6551,17,[2,5,5,131]⟩,
  ⟨6637,2,[2,2,3,7,79]⟩,
  ⟨6659,2,[2,3329]⟩,
  ⟨6761,3,[2,2,2,5,13,13]⟩,
  ⟨6823,3,[2,3,3,379]⟩,
  ⟨6959,7,[2,7,7,71]⟩,
  ⟨6967,5,[2,3,3,3,3,43]⟩,
  ⟨6977,3,[2,2,2,2,2,2,109]⟩,
  ⟨7001,3,[2,2,2,5,5,5,7]⟩,
  ⟨7211,2,[2,5,7,103]⟩,
  ⟨7253,2,[2,2,7,7,37]⟩,
  ⟨7321,7,[2,2,2,3,5,61]⟩,
  ⟨7607,5,[2,3803]⟩,
  ⟨7853,2,[2,2,13,151]⟩]

theorem good17 : rows17.all checks = true := by decide +kernel

#print axioms good17
end MathFleet.W406.LucasScalars
