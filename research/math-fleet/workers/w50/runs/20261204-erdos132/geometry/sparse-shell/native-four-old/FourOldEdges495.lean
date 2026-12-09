module
prelude
public import FourOldPackedEdges
public import FourOldPacked495
@[expose] public section
namespace Erdos132.SparseFourOld
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pair_cover_495 : (List.range 33).all (allEdgesIncluded table495) = true := by decide
#print axioms pair_cover_495
end Erdos132.SparseFourOld
