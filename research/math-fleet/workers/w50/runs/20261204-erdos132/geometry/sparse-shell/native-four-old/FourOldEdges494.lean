module
prelude
public import FourOldPackedEdges
public import FourOldPacked494
@[expose] public section
namespace Erdos132.SparseFourOld
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pair_cover_494 : (List.range 29).all (allEdgesIncluded table494) = true := by decide
#print axioms pair_cover_494
end Erdos132.SparseFourOld
