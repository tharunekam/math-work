import FiveGuardRows
import W117ExactFive161Leaf21607Original

namespace W117Five161
open Green17Bridge

theorem model21607 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21607.eval f = true :=
  guardModels f row21607 W117ExactGuardFive161Leaf21607.reds W117ExactGuardFive161Leaf21607.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21607.original f hf)

end W117Five161
