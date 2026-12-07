import Five166Rows
import W117ExactFive166Leaf21629Original

namespace W117Five166
open Green17Bridge

theorem model21629 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21629.eval f = true :=
  guardModels f row21629 W117ExactGuardFive166Leaf21629.reds W117ExactGuardFive166Leaf21629.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21629.original f hf)

end W117Five166
