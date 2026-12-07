prelude
import EndpointSeeds

namespace Rule30EasternWitness
open Rule30EndpointSeeds (orbit orbit_law)
open Rule30SharpFlipTransfer (Orbit Law)

def witness : Orbit := orbit 0x7e75555 16

theorem witness_law : Law witness := orbit_law _ _

theorem black_prefix : ∀ i : Fin 9, witness i.val 0 = true := by decide +kernel

theorem before_nine : ∀ i : Fin 9,
    ¬ (witness i.val 1 = false ∧ witness i.val 2 = true) := by decide +kernel

theorem at_nine : witness 9 1 = false ∧ witness 9 2 = true := by decide +kernel

end Rule30EasternWitness
#print axioms Rule30EasternWitness.witness_law
#print axioms Rule30EasternWitness.black_prefix
#print axioms Rule30EasternWitness.before_nine
#print axioms Rule30EasternWitness.at_nine
