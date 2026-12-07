module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows11 : List Entry := [
  ⟨1553,3,[2,2,2,2,97]⟩,
  ⟨1559,19,[2,19,41]⟩,
  ⟨1567,3,[2,3,3,3,29]⟩,
  ⟨1583,5,[2,7,113]⟩,
  ⟨1607,5,[2,11,73]⟩,
  ⟨1613,3,[2,2,13,31]⟩,
  ⟨1619,2,[2,809]⟩,
  ⟨1637,2,[2,2,409]⟩,
  ⟨1669,2,[2,2,3,139]⟩,
  ⟨1733,2,[2,2,433]⟩,
  ⟨1753,7,[2,2,2,3,73]⟩,
  ⟨1811,6,[2,5,181]⟩,
  ⟨1861,2,[2,2,3,5,31]⟩,
  ⟨1879,6,[2,3,313]⟩,
  ⟨1901,2,[2,2,5,5,19]⟩,
  ⟨1949,2,[2,2,487]⟩]

theorem good11 : rows11.all checks = true := by decide +kernel

#print axioms good11
end MathFleet.W406.LucasScalars
