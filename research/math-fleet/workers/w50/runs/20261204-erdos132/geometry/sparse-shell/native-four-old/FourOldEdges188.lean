module
prelude
public import FourOldPackedEdges
public import FourOldPacked188
@[expose] public section
namespace Erdos132.SparseFourOld
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pair_cover_188 : (List.range 30).all (allEdgesIncluded table188) = true := by decide
#print axioms pair_cover_188
end Erdos132.SparseFourOld
