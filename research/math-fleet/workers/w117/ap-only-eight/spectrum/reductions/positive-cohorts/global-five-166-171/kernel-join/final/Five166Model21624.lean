import Five166Rows
import W117ExactFive166Leaf21624Original

namespace W117Five166
open Green17Bridge

theorem model21624 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21624.eval f = true :=
  guardModels f row21624 W117ExactGuardFive166Leaf21624.reds W117ExactGuardFive166Leaf21624.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21624.original f hf)

end W117Five166
