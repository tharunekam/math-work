import FiveGuardRows
import W117ExactFive161Leaf21606Original

namespace W117Five161
open Green17Bridge

theorem model21606 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21606.eval f = true :=
  guardModels f row21606 W117ExactGuardFive161Leaf21606.reds W117ExactGuardFive161Leaf21606.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21606.original f hf)

end W117Five161
