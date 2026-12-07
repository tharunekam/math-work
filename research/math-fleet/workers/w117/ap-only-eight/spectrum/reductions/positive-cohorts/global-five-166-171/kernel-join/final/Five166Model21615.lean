import Five166Rows
import W117ExactFive166Leaf21615Original

namespace W117Five166
open Green17Bridge

theorem model21615 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21615.eval f = true :=
  guardModels f row21615 W117ExactGuardFive166Leaf21615.reds W117ExactGuardFive166Leaf21615.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21615.original f hf)

end W117Five166
