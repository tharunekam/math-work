import FiveGuardRows
import W117ExactFive161Leaf21613Original

namespace W117Five161
open Green17Bridge

theorem model21613 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21613.eval f = true :=
  guardModels f row21613 W117ExactGuardFive161Leaf21613.reds W117ExactGuardFive161Leaf21613.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21613.original f hf)

end W117Five161
