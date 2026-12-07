module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows37 : List Entry := [
  ⟨2010103,3,[2,3,31,101,107]⟩,
  ⟨2015441,6,[2,2,2,2,5,7,59,61]⟩,
  ⟨2096893,2,[2,2,3,3,7,53,157]⟩,
  ⟨2160841,13,[2,2,2,3,5,11,1637]⟩,
  ⟨2173967,5,[2,503,2161]⟩,
  ⟨2181449,3,[2,2,2,367,743]⟩,
  ⟨2208809,6,[2,2,2,7,39443]⟩,
  ⟨2253397,2,[2,2,3,79,2377]⟩,
  ⟨2332541,2,[2,2,5,7,16661]⟩,
  ⟨2358007,3,[2,3,7,23,2441]⟩,
  ⟨2473453,2,[2,2,3,3,127,541]⟩,
  ⟨2474881,11,[2,2,2,2,2,2,2,3,5,1289]⟩,
  ⟨2546119,3,[2,3,3,37,3823]⟩,
  ⟨2719153,5,[2,2,2,2,3,3,23,821]⟩,
  ⟨2734307,2,[2,1367153]⟩,
  ⟨2795521,37,[2,2,2,2,2,2,2,2,2,2,2,3,5,7,13]⟩]

theorem good37 : rows37.all checks = true := by decide +kernel

#print axioms good37
end MathFleet.W406.LucasScalars
