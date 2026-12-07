import Five166Rows
import W117ExactFive166Leaf21606Original

namespace W117Five166
open Green17Bridge

theorem model21606 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21606.eval f = true :=
  guardModels f row21606 W117ExactGuardFive166Leaf21606.reds W117ExactGuardFive166Leaf21606.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21606.original f hf)

end W117Five166
