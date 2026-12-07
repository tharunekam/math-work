import Five166Rows
import W117ExactFive166Leaf21613Original

namespace W117Five166
open Green17Bridge

theorem model21613 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21613.eval f = true :=
  guardModels f row21613 W117ExactGuardFive166Leaf21613.reds W117ExactGuardFive166Leaf21613.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21613.original f hf)

end W117Five166
