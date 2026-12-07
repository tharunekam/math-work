import FiveGuardRows
import W117ExactFive161Leaf21622Original

namespace W117Five161
open Green17Bridge

theorem model21622 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21622.eval f = true :=
  guardModels f row21622 W117ExactGuardFive161Leaf21622.reds W117ExactGuardFive161Leaf21622.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21622.original f hf)

end W117Five161
