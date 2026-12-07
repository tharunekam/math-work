import Five166Rows
import W117ExactFive166Leaf21631Original

namespace W117Five166
open Green17Bridge

theorem model21631 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21631.eval f = true :=
  guardModels f row21631 W117ExactGuardFive166Leaf21631.reds W117ExactGuardFive166Leaf21631.blues
    (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21631.original f hf)

end W117Five166
