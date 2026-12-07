import Five166Rows
import W117ExactFive166Leaf21608Original

namespace W117Five166
open Green17Bridge

theorem model21608 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21608.eval f = true :=
  guardModels f row21608 W117ExactGuardFive166Leaf21608.reds W117ExactGuardFive166Leaf21608.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21608.original f hf)

end W117Five166
