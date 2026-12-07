import Five166Rows
import W117ExactFive166Leaf21630Original

namespace W117Five166
open Green17Bridge

theorem model21630 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21630.eval f = true :=
  guardModels f row21630 W117ExactGuardFive166Leaf21630.reds W117ExactGuardFive166Leaf21630.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21630.original f hf)

end W117Five166
