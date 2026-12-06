import W51SponsorSparseChunks

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b1_0 : W51.SponsorSparseChunks.children 20 0
    [0]=[2] := by decide +kernel

theorem level1 : W51.SponsorSparseFast.frontier 20 1=[2] :=
  W51.SponsorSparseChunks.advance 20 0 rfl b1_0

#print axioms level1
end W51.SparseBlocks20
