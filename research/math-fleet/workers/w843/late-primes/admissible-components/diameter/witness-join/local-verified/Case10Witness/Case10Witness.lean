import Case10WitnessRows00
import Case10WitnessRows01
import Case10WitnessRows02
import Case10WitnessRows03
import Case10WitnessRows04
import Case10WitnessRows05
import Case10WitnessRows06
import Case10WitnessRows07
import Case10WitnessRows08
import Case10WitnessRows09
import Case10WitnessRows10
import Case10WitnessRows11
import Case10WitnessRows12
import Case10WitnessRows13
import Case10WitnessRows14
import Case10WitnessRows15

namespace Fleet687.Component.Case10
open Fleet687.Component Fleet687.Component.WitnessRows
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem constructiveWitness : ∃ xs : List Nat, Walk 10 0 xs ∧ 4423 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨witnessTail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  change AvoidsOdd witnessPoints
  have evidence : Sound witnessPoints modulusRows := soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (verifiedRows0) verifiedRows1) verifiedRows2) verifiedRows3) verifiedRows4) verifiedRows5) verifiedRows6) verifiedRows7) verifiedRows8) verifiedRows9) verifiedRows10) verifiedRows11) verifiedRows12) verifiedRows13) verifiedRows14) verifiedRows15
  exact avoidsOddOfRows evidence (by decide +kernel)

#print axioms constructiveWitness
end Fleet687.Component.Case10
