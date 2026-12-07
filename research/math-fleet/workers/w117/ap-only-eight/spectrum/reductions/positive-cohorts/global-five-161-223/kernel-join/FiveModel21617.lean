import FiveGuardRows
import W117ExactFive161Leaf21617Original

namespace W117Five161
open Green17Bridge

theorem model21617 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21617.eval f = true :=
  guardModels f row21617 W117ExactGuardFive161Leaf21617.reds W117ExactGuardFive161Leaf21617.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21617.original f hf)

end W117Five161
