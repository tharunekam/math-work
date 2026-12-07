import FiveGuardRows
import W117ExactFive161Leaf21619Original

namespace W117Five161
open Green17Bridge

theorem model21619 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21619.eval f = true :=
  guardModels f row21619 W117ExactGuardFive161Leaf21619.reds W117ExactGuardFive161Leaf21619.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21619.original f hf)

end W117Five161
