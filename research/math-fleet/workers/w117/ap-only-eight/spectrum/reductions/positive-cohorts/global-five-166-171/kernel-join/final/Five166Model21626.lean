import Five166Rows
import W117ExactFive166Leaf21626Original

namespace W117Five166
open Green17Bridge

theorem model21626 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21626.eval f = true :=
  guardModels f row21626 W117ExactGuardFive166Leaf21626.reds W117ExactGuardFive166Leaf21626.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21626.original f hf)

end W117Five166
