import FiveGuardRows
import W117ExactFive161Leaf21609Original

namespace W117Five161
open Green17Bridge

theorem model21609 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21609.eval f = true :=
  guardModels f row21609 W117ExactGuardFive161Leaf21609.reds W117ExactGuardFive161Leaf21609.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21609.original f hf)

end W117Five161
