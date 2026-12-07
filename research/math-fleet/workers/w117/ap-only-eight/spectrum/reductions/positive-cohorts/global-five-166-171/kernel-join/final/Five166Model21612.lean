import Five166Rows
import W117ExactFive166Leaf21612Original

namespace W117Five166
open Green17Bridge

theorem model21612 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21612.eval f = true :=
  guardModels f row21612 W117ExactGuardFive166Leaf21612.reds W117ExactGuardFive166Leaf21612.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21612.original f hf)

end W117Five166
