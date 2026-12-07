import Five166Rows
import AllFiveOriginal

namespace W117Five166
open Green17Bridge

theorem model21603 (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    row21603.eval f = true :=
  guardModels f row21603 [170,203,229,248,261] [] (by decide +kernel) (by decide +kernel)
    (fun hr _ => W117Five171.globalFive f hf hr)

end W117Five166
