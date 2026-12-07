import Five166Rows
import W117ExactFive166Leaf21617Original

namespace W117Five166
open Green17Bridge

theorem model21617 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21617.eval f = true :=
  guardModels f row21617 W117ExactGuardFive166Leaf21617.reds W117ExactGuardFive166Leaf21617.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21617.original f hf)

end W117Five166
