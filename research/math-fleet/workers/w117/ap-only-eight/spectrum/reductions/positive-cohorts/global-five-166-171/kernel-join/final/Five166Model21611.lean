import Five166Rows
import W117ExactFive166Leaf21611Original

namespace W117Five166
open Green17Bridge

theorem model21611 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21611.eval f = true :=
  guardModels f row21611 W117ExactGuardFive166Leaf21611.reds W117ExactGuardFive166Leaf21611.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21611.original f hf)

end W117Five166
