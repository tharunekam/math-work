import Five166Rows
import W117ExactFive166Leaf21625Original

namespace W117Five166
open Green17Bridge

theorem model21625 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21625.eval f = true :=
  guardModels f row21625 W117ExactGuardFive166Leaf21625.reds W117ExactGuardFive166Leaf21625.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21625.original f hf)

end W117Five166
