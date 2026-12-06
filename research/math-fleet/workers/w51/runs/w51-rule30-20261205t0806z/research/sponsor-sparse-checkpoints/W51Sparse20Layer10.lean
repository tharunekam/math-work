import W51Sparse20Layer09

namespace W51.SparseBlocks20

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem b10_0 : W51.SponsorSparseChunks.children 20 9
    [147734,94486,33110,229718,180566,140886,71206,206374]=[409878,94486,880918,819542,1016150,180566,966998,665174,595494,857638,206374] := by decide +kernel

private theorem b10_1 : W51.SponsorSparseChunks.children 20 9
    [49958,246566,37670,103206]=[574246,508710,37670,627494] := by decide +kernel

theorem level10 : W51.SponsorSparseFast.frontier 20 10=[409878,94486,880918,819542,1016150,180566,966998,665174,595494,857638,206374,574246,508710,37670,627494] :=
  W51.SponsorSparseChunks.advance 20 9 level9 (W51.SponsorSparseChunks.glue b10_0 b10_1)

#print axioms level10
end W51.SparseBlocks20
