module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows24 : List Entry := [
  ⟨24179,2,[2,7,11,157]⟩,
  ⟨24239,13,[2,12119]⟩,
  ⟨24337,5,[2,2,2,2,3,3,13,13]⟩,
  ⟨24421,7,[2,2,3,5,11,37]⟩,
  ⟨25997,2,[2,2,67,97]⟩,
  ⟨26161,13,[2,2,2,2,3,5,109]⟩,
  ⟨26177,3,[2,2,2,2,2,2,409]⟩,
  ⟨26317,6,[2,2,3,3,17,43]⟩,
  ⟨26407,5,[2,3,3,3,3,163]⟩,
  ⟨26863,5,[2,3,11,11,37]⟩,
  ⟨27241,17,[2,2,2,3,5,227]⟩,
  ⟨27791,7,[2,5,7,397]⟩,
  ⟨28069,7,[2,2,3,2339]⟩,
  ⟨29077,2,[2,2,3,2423]⟩,
  ⟨29723,2,[2,7,11,193]⟩,
  ⟨30047,5,[2,83,181]⟩]

theorem good24 : rows24.all checks = true := by decide +kernel

#print axioms good24
end MathFleet.W406.LucasScalars
