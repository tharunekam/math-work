import Symbolic
namespace OMA.E107CompactProof
open OMA.E107ReachCNF OMA.E107ReachBridge Fleet107
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem arrayBridge (rs : List Row) : S 0 rs = (E107VerifiedSelection.select selectedMask (rs.map fun r => encode r.lits).toArray).toList := by
  simp only [S, E107VerifiedSelection.select, List.toList_toArray, E107VerifiedSelection.chooseFrom_map]
theorem packedRows_eq : (List.range 9538).map packedClause = selectedBase.toList :=
  Eq.trans (congrArg (List.map packedClause) List.range_eq_range')
    (Eq.trans allBlocks.2 (arrayBridge rows))
#print axioms packedRows_eq
end OMA.E107CompactProof
