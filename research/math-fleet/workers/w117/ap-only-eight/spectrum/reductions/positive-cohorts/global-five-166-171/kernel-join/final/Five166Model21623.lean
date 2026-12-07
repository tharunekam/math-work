import Five166Rows
import W117ExactFive166Leaf21623Original

namespace W117Five166
open Green17Bridge

theorem model21623 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21623.eval f = true :=
  guardModels f row21623 W117ExactGuardFive166Leaf21623.reds W117ExactGuardFive166Leaf21623.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21623.original f hf)

end W117Five166
