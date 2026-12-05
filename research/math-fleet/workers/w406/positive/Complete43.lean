import MathFleet.W406.Forest47.Root
import MathFleet.W406.ReflectedOuter

/-! Reassemble W114's finite prime-43 case from its original zero cut obligations. -/
namespace MathFleet.W406.Complete43
open MathFleet.W114

theorem finish43 (cuts : Forest47.CutProofs) :
    Derives 46 43 2 16777216 {13,19,31,43} :=
  ReflectedOuter.finish43 (Forest47.finish47 cuts)

end MathFleet.W406.Complete43
