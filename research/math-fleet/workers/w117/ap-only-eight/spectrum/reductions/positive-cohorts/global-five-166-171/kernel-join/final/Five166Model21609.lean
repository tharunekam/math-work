import Five166Rows
import W117ExactFive166Leaf21609Original

namespace W117Five166
open Green17Bridge

theorem model21609 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21609.eval f = true :=
  guardModels f row21609 W117ExactGuardFive166Leaf21609.reds W117ExactGuardFive166Leaf21609.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21609.original f hf)

end W117Five166
