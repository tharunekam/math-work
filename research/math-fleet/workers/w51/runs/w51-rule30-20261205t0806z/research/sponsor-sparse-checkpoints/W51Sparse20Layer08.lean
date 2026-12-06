import W51Sparse20Layer07

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b8_0 : W51.SponsorSparseChunks.children 20 7
    [278,12566,342,9814,5670,9766,806,4902]=[16662,28950,33110,49494,9814,5670,9766,49958,37670] := by decide +kernel

theorem level8 : W51.SponsorSparseFast.frontier 20 8=[16662,28950,33110,49494,9814,5670,9766,49958,37670] :=
  W51.SponsorSparseChunks.advance 20 7 level7 b8_0

#print axioms level8
end W51.SparseBlocks20
