import W51Sparse20Layer03

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b4_0 : W51.SponsorSparseChunks.children 20 3
    [22,38]=[22,86,38] := by decide +kernel

theorem level4 : W51.SponsorSparseFast.frontier 20 4=[22,86,38] :=
  W51.SponsorSparseChunks.advance 20 3 level3 b4_0

#print axioms level4
end W51.SparseBlocks20
