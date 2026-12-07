import Five166Rows
import W117ExactFive166Leaf21622Original

namespace W117Five166
open Green17Bridge

theorem model21622 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21622.eval f = true :=
  guardModels f row21622 W117ExactGuardFive166Leaf21622.reds W117ExactGuardFive166Leaf21622.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21622.original f hf)

end W117Five166
