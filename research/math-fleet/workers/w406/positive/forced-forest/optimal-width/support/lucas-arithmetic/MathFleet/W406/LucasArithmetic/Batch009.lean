module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows9 : List Entry := [
  ⟨1033,5,[2,2,2,3,43]⟩,
  ⟨1051,7,[2,3,5,5,7]⟩,
  ⟨1061,2,[2,2,5,53]⟩,
  ⟨1093,5,[2,2,3,7,13]⟩,
  ⟨1109,2,[2,2,277]⟩,
  ⟨1151,17,[2,5,5,23]⟩,
  ⟨1153,5,[2,2,2,2,2,2,2,3,3]⟩,
  ⟨1163,5,[2,7,83]⟩,
  ⟨1181,7,[2,2,5,59]⟩,
  ⟨1187,2,[2,593]⟩,
  ⟨1193,3,[2,2,2,149]⟩,
  ⟨1213,2,[2,2,3,101]⟩,
  ⟨1231,3,[2,3,5,41]⟩,
  ⟨1237,2,[2,2,3,103]⟩,
  ⟨1249,7,[2,2,2,2,2,3,13]⟩,
  ⟨1289,6,[2,2,2,7,23]⟩]

theorem good9 : rows9.all checks = true := by decide +kernel

#print axioms good9
end MathFleet.W406.LucasScalars
