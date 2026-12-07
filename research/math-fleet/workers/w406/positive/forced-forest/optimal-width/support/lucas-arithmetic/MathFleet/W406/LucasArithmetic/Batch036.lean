module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows36 : List Entry := [
  ⟨1237783,3,[2,3,7,13,2267]⟩,
  ⟨1257547,2,[2,3,31,6761]⟩,
  ⟨1292659,2,[2,3,215443]⟩,
  ⟨1301257,10,[2,2,2,3,3,11,31,53]⟩,
  ⟨1356247,3,[2,3,3,75347]⟩,
  ⟨1367153,3,[2,2,2,2,85447]⟩,
  ⟨1397761,11,[2,2,2,2,2,2,2,2,2,2,3,5,7,13]⟩,
  ⟨1418063,5,[2,37,19163]⟩,
  ⟨1499963,2,[2,113,6637]⟩,
  ⟨1519153,5,[2,2,2,2,3,31649]⟩,
  ⟨1522051,3,[2,3,5,5,73,139]⟩,
  ⟨1679641,11,[2,2,2,3,5,13997]⟩,
  ⟨1685503,3,[2,3,3,3,7,7,7,7,13]⟩,
  ⟨1698881,6,[2,2,2,2,2,2,5,5309]⟩,
  ⟨1983103,3,[2,3,11,30047]⟩,
  ⟨1994623,3,[2,3,7,47491]⟩]

theorem good36 : rows36.all checks = true := by decide +kernel

#print axioms good36
end MathFleet.W406.LucasScalars
