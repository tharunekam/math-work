import FiveGuardRows
import W117ExactFive161Leaf21616Original

namespace W117Five161
open Green17Bridge

theorem model21616 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21616.eval f = true :=
  guardModels f row21616 W117ExactGuardFive161Leaf21616.reds W117ExactGuardFive161Leaf21616.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21616.original f hf)

end W117Five161
