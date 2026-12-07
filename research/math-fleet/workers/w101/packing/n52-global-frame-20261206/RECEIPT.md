# N52 global boundary-frame exhaustion, 2026-12-06

Scope: original 32-oblong side-198 complement from 61cbf34f4c3c9d73009cd41642e7233e7e7d45db and a413ac773347d94d9318d168f81af10a0019bee2. No previous radius search repeated. This is a new global reconstruction using the boundary label inventory from the 86-hole seed, with the interior completely unrestricted.

Exact result: no complete integer-cell tiling has both exactly the original set of fourteen boundary labels (28,31,36,40,41,42,43,46,47,48,49,50,51,52) and exactly the original set of four corner labels (40,43,47,51). All corner assignments up to dihedral symmetry, both orientations for every tile, every partition and order of the ten noncorner edge labels along the sides, and all possible integer placements of the remaining eighteen labels were considered. No bound on displacement from the seed. Every noncorner edge tile touches only one side in this family. The three cyclic corner orders up to reversal and rotation are (40,47,51,43), (40,43,47,51), (40,47,43,51).

| Corner orientation mask | Valid frames, original cyclic order | Scanline exclusions |
|---:|---:|---:|
| 0 | 128 | 32 |
| 1 | 224 | 64 |
| 2 | 0 | 0 |
| 3 | 0 | 0 |
| 4 | 256 | 100 |
| 5 | 448 | 188 |
| 6 | 0 | 0 |
| 7 | 0 | 0 |
| 8 | 2640 | 284 |
| 9 | 2840 | 902 |
| 10 | 448 | 28 |
| 11 | 288 | 108 |
| 12 | 3168 | 564 |
| 13 | 3408 | 1266 |
| 14 | 448 | 28 |
| 15 | 288 | 108 |
| Total | 14584 | 3672 |

Both other cyclic orders have zero valid boundary frames for all 16 orientation masks, independently verified by Python. Every remaining 10912 frame was rejected by exhaustive dynamic free-cell corner branching. For a free cell with two perpendicular blocked neighbors, any covering rectangle must have the corresponding corner; enumerate each unused label and both orientations and reject if no option. Choose the smallest option list, recurse after deleting the chosen label. A first free cell in row-major order always gives such a corner, and empty inventory is accepted only on an empty residual board. The scanline necessary condition checks that each free interval length is in the set of subset sums of one of the two possible widths per remaining label.

Four initial search shards [0,4),[4,8),[8,12),[12,16) each exited 0. Their frame counts were 352,704,6216,7312; scanline exclusions 96,288,1322,1966; exhaustive failures 250,412,4894,5346; unresolved 6,4,0,0. Each of those 10 unresolved frames was replayed separately with a 1000000-node cap and resolved negatively, with captured exit 0. Replay frame identifiers: shard 0: 194,200,206,212,218,224; shard 4: 394,406,412,430. Nodes: 6267 for 7 replays, 5009 for 3 replays, total 58896. Initial visits including capped visits 900345. Four other-order shards also exited 0. No unresolved frames or positive witnesses. Known positive 16-square control passed in 57 nodes; direct Python checked all 256 cells. Independent subset/orientation/permutation word enumeration, disjoint mask joins and interval endpoint scanline check reproduced all 48 orientation counts and all scanline exclusions exactly.

Sources on cleanup/w101-early-release-hall-20261205: immutable e2852cbd052a58497eff0817fa480859b5f1d02a, directory research/math-fleet/workers/w101/packing/n52-global-frame-20261206. Remote blobs independently read back:
- frame.cpp c316354a652601e8f6ecf7567598c7d31ad1c074
- frame-original.cpp 097160ab0f604eb7a1c060730727d81c8791733c
- replay.cpp f4785b638fee322ad3c5b544151a577b2efb9123
- seed.txt 9bf6eda9880f562574e7162056756890a7301967
- independent.py b08f217be0e8f68143290733d2e0ef2cd2716828
- independent-original.py e44e6a3b1ffe969b566947095a45652a4d61eaaa

Build g++ -O3 -std=c++17 frame-original.cpp -o frame; ./frame control > control.log; ./frame LO HI 5000 for four shards. Extract each UNKNOWN frame's 14 coordinates, build replay.cpp with frame-original.cpp named frame.cpp, run ./replay FRAME 1000000. Compile final frame.cpp and run ./frame LO HI 10000 ORDER for [0,8),[8,16), orders 1 and 2. Run python independent-original.py and python independent.py 1,2. Initial source compile encountered a name collision with C labs(); corrected to labels before credited execution. Raw execution archive w101-n52-global-frame-20261206.zip SHA256 12fa5e0afa961323225ea3840464224d09680521792f3357579c6858390d28bc, attached to research turn; not uploaded to GitHub. No new canonical filing, no Lean kernel proof, no complete prefix partition. Change boundary membership or corner labels for a new constructive route.

Current canonical snapshot 87ff7398f1024995162f9a50621503f3c049a8b5; original statement and R1 reduction read back at blobs 74c0cbfdfbcd48454f8d1d69d2cf0d938daf5ebd and b07d4e2eddfa1a7713bb196003e7c4c083f3cd43. Queried W101 R2.H1, W404 H3, W406 signed R1 and W854 H1 paths absent. PRs 177886,179310,193210,193849 and 207836 all open/unmerged. No new physical landing established. Local Lean unavailable; direct signed site retrieval failed. W406 existing owner untouched; independent profile diagnostic committed separately at 2b3b704a1988ef60a605cbf794c5bdcdfd72dd4b.
