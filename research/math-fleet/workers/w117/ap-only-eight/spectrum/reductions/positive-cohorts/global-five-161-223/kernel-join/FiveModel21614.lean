import FiveGuardRows
import W117ExactFive161Leaf21614Original

namespace W117Five161
open Green17Bridge

theorem model21614 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21614.eval f = true :=
  guardModels f row21614 W117ExactGuardFive161Leaf21614.reds W117ExactGuardFive161Leaf21614.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21614.original f hf)

end W117Five161
