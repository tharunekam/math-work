import W51Sparse20Layer32

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b33_0 : W51.SponsorSparseChunks.children 20 32
    [9547820331944001814,21058199426242086,5191000261103785510]=[27994564405653553430,21058199426242086] := by decide +kernel

theorem level33 : W51.SponsorSparseFast.frontier 20 33=[27994564405653553430,21058199426242086] :=
  W51.SponsorSparseChunks.advance 20 32 level32 b33_0

#print axioms level33
end W51.SparseBlocks20
