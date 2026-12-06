import W51Sparse20Layer33

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b34_0 : W51.SponsorSparseChunks.children 20 33
    [27994564405653553430,21058199426242086]=[] := by decide +kernel

theorem level34 : W51.SponsorSparseFast.frontier 20 34=[] :=
  W51.SponsorSparseChunks.advance 20 33 level33 b34_0

#print axioms level34
end W51.SparseBlocks20
