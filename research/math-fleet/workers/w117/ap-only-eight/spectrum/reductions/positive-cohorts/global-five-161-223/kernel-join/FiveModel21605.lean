import FiveGuardRows
import W117ExactFive161Leaf21605Original

namespace W117Five161
open Green17Bridge

theorem model21605 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21605.eval f = true :=
  guardModels f row21605 W117ExactGuardFive161Leaf21605.reds W117ExactGuardFive161Leaf21605.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21605.original f hf)

end W117Five161
