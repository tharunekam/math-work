import Five166Rows
import W117ExactFive166Leaf21627Original

namespace W117Five166
open Green17Bridge

theorem model21627 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21627.eval f = true :=
  guardModels f row21627 W117ExactGuardFive166Leaf21627.reds W117ExactGuardFive166Leaf21627.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21627.original f hf)

end W117Five166
