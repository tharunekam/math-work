import FiveGuardRows
import W117ExactFive161Leaf21603Original

namespace W117Five161
open Green17Bridge

theorem model21603 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21603.eval f = true :=
  guardModels f row21603 W117ExactGuardFive161Leaf21603.reds W117ExactGuardFive161Leaf21603.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21603.original f hf)

end W117Five161
