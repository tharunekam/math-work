import Five166Rows
import W117ExactFive166Leaf21621Original

namespace W117Five166
open Green17Bridge

theorem model21621 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21621.eval f = true :=
  guardModels f row21621 W117ExactGuardFive166Leaf21621.reds W117ExactGuardFive166Leaf21621.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21621.original f hf)

end W117Five166
