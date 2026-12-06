import Case9WitnessRows00
import Case9WitnessRows01
import Case9WitnessRows02
import Case9WitnessRows03
import Case9WitnessRows04
import Case9WitnessRows05
import Case9WitnessRows06
import Case9WitnessRows07
import Case9WitnessRows08
import Case9WitnessRows09
import Case9WitnessRows10
import Case9WitnessRows11
import Case9WitnessRows12
import Case9WitnessRows13

namespace Fleet687.Component.Case9
open Fleet687.Component Fleet687.Component.WitnessRows
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem constructiveWitness : ∃ xs : List Nat, Walk 9 0 xs ∧ 3454 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨witnessTail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  change AvoidsOdd witnessPoints
  have evidence : Sound witnessPoints modulusRows := soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (soundAppend (verifiedRows0) verifiedRows1) verifiedRows2) verifiedRows3) verifiedRows4) verifiedRows5) verifiedRows6) verifiedRows7) verifiedRows8) verifiedRows9) verifiedRows10) verifiedRows11) verifiedRows12) verifiedRows13
  exact avoidsOddOfRows evidence (by decide +kernel)

#print axioms constructiveWitness
end Fleet687.Component.Case9
