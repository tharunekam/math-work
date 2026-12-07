module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows19 : List Entry := [
  ⟨9661,2,[2,2,3,5,7,23]⟩,
  ⟨9679,3,[2,3,1613]⟩,
  ⟨9803,2,[2,13,13,29]⟩,
  ⟨9829,10,[2,2,3,3,3,7,13]⟩,
  ⟨10067,2,[2,7,719]⟩,
  ⟨10223,5,[2,19,269]⟩,
  ⟨10253,2,[2,2,11,233]⟩,
  ⟨10427,2,[2,13,401]⟩,
  ⟨10499,2,[2,29,181]⟩,
  ⟨10639,6,[2,3,3,3,197]⟩,
  ⟨10733,2,[2,2,2683]⟩,
  ⟨10831,7,[2,3,5,19,19]⟩,
  ⟨11059,10,[2,3,19,97]⟩,
  ⟨11149,10,[2,2,3,929]⟩,
  ⟨11423,5,[2,5711]⟩,
  ⟨11633,3,[2,2,2,2,727]⟩]

theorem good19 : rows19.all checks = true := by decide +kernel

#print axioms good19
end MathFleet.W406.LucasScalars
