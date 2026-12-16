import E19PrunedMiddleGeometry
import E19NineSpareBank

namespace E19PrunedNinePhysical
open E19CensusInduction E19SurvivorSafety E19Unordered

theorem original (rows : List Nat) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = 9) :
    SafePrefix rows ∨ ∃ model code, Equivalent 12 rows model ∧ E19Packed.good 12 (model,code) = true :=
  E19NineSpare.transfer E19NineSpareBank.checked (E19PrunedMiddle.nine_alternative rows legal nd size) legal nd

end E19PrunedNinePhysical
#print axioms E19PrunedNinePhysical.original
