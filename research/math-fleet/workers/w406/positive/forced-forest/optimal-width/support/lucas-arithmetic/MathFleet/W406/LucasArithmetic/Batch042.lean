module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows42 : List Entry := [
  ⟨11184127,6,[2,3,257,7253]⟩,
  ⟨11273579,2,[2,5636789]⟩,
  ⟨12534271,3,[2,3,5,7,17,3511]⟩,
  ⟨12535807,3,[2,3,199,10499]⟩,
  ⟨12766801,7,[2,2,2,2,3,5,5,10639]⟩,
  ⟨12867583,6,[2,3,7,13,23567]⟩,
  ⟨12911741,2,[2,2,5,23,28069]⟩,
  ⟨12965047,3,[2,3,2160841]⟩,
  ⟨13192507,2,[2,3,3,29,127,199]⟩,
  ⟨13338749,2,[2,2,61,54667]⟩,
  ⟨13393927,5,[2,3,3,7,13,13,17,37]⟩,
  ⟨13394431,6,[2,3,3,3,5,7,19,373]⟩,
  ⟨13520383,3,[2,3,2253397]⟩,
  ⟨13645469,2,[2,2,3411367]⟩,
  ⟨13730897,3,[2,2,2,2,131,6551]⟩,
  ⟨14534647,3,[2,3,7,401,863]⟩]

theorem good42 : rows42.all checks = true := by decide +kernel

#print axioms good42
end MathFleet.W406.LucasScalars
