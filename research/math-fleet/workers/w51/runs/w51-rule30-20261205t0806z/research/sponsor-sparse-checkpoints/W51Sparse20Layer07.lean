import W51Sparse20Layer06

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b7_0 : W51.SponsorSparseChunks.children 20 6
    [278,342,1622,1574,806]=[278,12566,342,9814,5670,9766,806,4902] := by decide +kernel

theorem level7 : W51.SponsorSparseFast.frontier 20 7=[278,12566,342,9814,5670,9766,806,4902] :=
  W51.SponsorSparseChunks.advance 20 6 level6 b7_0

#print axioms level7
end W51.SparseBlocks20
