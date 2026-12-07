module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows30 : List Entry := [
  ⟨131071,3,[2,3,5,17,257]⟩,
  ⟨133213,2,[2,2,3,17,653]⟩,
  ⟨135721,7,[2,2,2,3,3,5,13,29]⟩,
  ⟨141601,7,[2,2,2,2,2,3,5,5,59]⟩,
  ⟨141907,2,[2,3,67,353]⟩,
  ⟨143467,7,[2,3,23911]⟩,
  ⟨144271,12,[2,3,3,5,7,229]⟩,
  ⟨147073,5,[2,2,2,2,2,2,2,3,383]⟩,
  ⟨149197,17,[2,2,3,12433]⟩,
  ⟨154591,6,[2,3,5,5153]⟩,
  ⟨155699,2,[2,77849]⟩,
  ⟨160813,2,[2,2,3,3,3,1489]⟩,
  ⟨162751,3,[2,3,5,5,5,7,31]⟩,
  ⟨164291,2,[2,5,7,2347]⟩,
  ⟨167863,3,[2,3,101,277]⟩,
  ⟨174761,3,[2,2,2,5,17,257]⟩]

theorem good30 : rows30.all checks = true := by decide +kernel

#print axioms good30
end MathFleet.W406.LucasScalars
