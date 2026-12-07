import FiveGuardRows
import W117ExactFive161Leaf21604Original

namespace W117Five161
open Green17Bridge

theorem model21604 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21604.eval f = true :=
  guardModels f row21604 W117ExactGuardFive161Leaf21604.reds W117ExactGuardFive161Leaf21604.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21604.original f hf)

end W117Five161
