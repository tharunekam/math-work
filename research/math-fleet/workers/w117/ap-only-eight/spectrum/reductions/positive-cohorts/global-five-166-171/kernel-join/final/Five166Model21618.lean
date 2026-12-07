import Five166Rows
import W117ExactFive166Leaf21618Original

namespace W117Five166
open Green17Bridge

theorem model21618 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21618.eval f = true :=
  guardModels f row21618 W117ExactGuardFive166Leaf21618.reds W117ExactGuardFive166Leaf21618.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21618.original f hf)

end W117Five166
