import Five166Rows
import W117ExactFive166Leaf21628Original

namespace W117Five166
open Green17Bridge

theorem model21628 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21628.eval f = true :=
  guardModels f row21628 W117ExactGuardFive166Leaf21628.reds W117ExactGuardFive166Leaf21628.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21628.original f hf)

end W117Five166
