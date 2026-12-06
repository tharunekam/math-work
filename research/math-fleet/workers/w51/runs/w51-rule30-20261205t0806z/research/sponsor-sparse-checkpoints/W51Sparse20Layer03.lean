import W51Sparse20Layer02

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b3_0 : W51.SponsorSparseChunks.children 20 2
    [6]=[22,38] := by decide +kernel

theorem level3 : W51.SponsorSparseFast.frontier 20 3=[22,38] :=
  W51.SponsorSparseChunks.advance 20 2 level2 b3_0

#print axioms level3
end W51.SparseBlocks20
