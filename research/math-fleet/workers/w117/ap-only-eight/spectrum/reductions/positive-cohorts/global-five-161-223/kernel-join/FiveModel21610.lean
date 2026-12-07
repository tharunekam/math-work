import FiveGuardRows
import W117ExactFive161Leaf21610Original

namespace W117Five161
open Green17Bridge

theorem model21610 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21610.eval f = true :=
  guardModels f row21610 W117ExactGuardFive161Leaf21610.reds W117ExactGuardFive161Leaf21610.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21610.original f hf)

end W117Five161
