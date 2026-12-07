import FiveGuardRows
import W117ExactFive161Leaf21620Original

namespace W117Five161
open Green17Bridge

theorem model21620 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21620.eval f = true :=
  guardModels f row21620 W117ExactGuardFive161Leaf21620.reds W117ExactGuardFive161Leaf21620.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21620.original f hf)

end W117Five161
