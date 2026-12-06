import W51Sparse20Layer08

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b9_0 : W51.SponsorSparseChunks.children 20 8
    [16662,28950,33110,49494,9814,5670,9766,49958]=[147734,94486,33110,229718,180566,140886,71206,206374,49958,246566] := by decide +kernel

private theorem b9_1 : W51.SponsorSparseChunks.children 20 8
    [37670]=[37670,103206] := by decide +kernel

theorem level9 : W51.SponsorSparseFast.frontier 20 9=[147734,94486,33110,229718,180566,140886,71206,206374,49958,246566,37670,103206] :=
  W51.SponsorSparseChunks.advance 20 8 level8 (W51.SponsorSparseChunks.glue b9_0 b9_1)

#print axioms level9
end W51.SparseBlocks20
