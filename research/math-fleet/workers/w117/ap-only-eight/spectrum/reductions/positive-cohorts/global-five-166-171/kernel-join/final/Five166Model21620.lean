import Five166Rows
import W117ExactFive166Leaf21620Original

namespace W117Five166
open Green17Bridge

theorem model21620 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21620.eval f = true :=
  guardModels f row21620 W117ExactGuardFive166Leaf21620.reds W117ExactGuardFive166Leaf21620.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21620.original f hf)

end W117Five166
