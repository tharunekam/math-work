import Five166Rows
import W117ExactFive166Leaf21604Original

namespace W117Five166
open Green17Bridge

theorem model21604 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21604.eval f = true :=
  guardModels f row21604 W117ExactGuardFive166Leaf21604.reds W117ExactGuardFive166Leaf21604.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21604.original f hf)

end W117Five166
