# N52 radius twelve: disjoint continuation, 2026-12-06 UTC

This run uses the same fixed 198-square, 28 initially placed labels and four missing labels as 5d35bf5186b94b72076281b51ab8d4e9f6e78582. Read the corrected all-32-label gap audit 52ab156b803329e16fa2e53e4cdbd83990becc1e. This is not a global N52 impossibility proof, a complete coordinate witness, or Lean acceptance.

## Exact continuation
The unchanged radius11-ac.cpp (92deb18dbd68328c9d1dfc9733a25c89fe8299a1, blob a4808939eb5b10cabccbdbca68a2642aa77dfec7, SHA256 ffd70b7192b70c9e0236f7ceb135fcdba9e76b6552fa7853be42ae3e3f793113) was recovered from the previous raw evidence ZIP and hashed. New prefix wrapper 3d307f6f9ad8152ad112a8f642423d2dda04dd7e (blob 0699952327f521e5ff9fd39b427474a31d31b354, SHA256 56b7e7c7c9224f7838635d4ab02debc470235f26e4059a0eddff7a2acf67e9fa) was remotely read back identically.

Compile g++ -std=c++17 -O3 -Wall -Wextra radius11-ac.cpp -o solver; g++ -std=c++17 -O3 -Wall -Wextra radius12-prefix.cpp -o prefix. The second compile warns about implicit return from renamed unused original_main, not called. The new wrapper calls the exact existing initializer, check and enumeration with a fixed first and second index and third index t in [lo,hi); the remainder is enumerated over indices greater than t. This partitions sets by their three smallest indices. Each terminal count is asserted against sum C(27-t,9). The solver's all-label gap assertions still pass. No pruning or underlying geometry was changed.

Eight original two-index invocations (solver 12 j lo hi for j=0..3, [lo,hi)=[5,10) or [10,18)) all exited 0. Twenty three-index invocations (prefix 12 j k lo hi, 0<=j<k<=4, [lo,hi)=[7,10) or [10,19)) all exited 0. Every terminal success count is zero. A Python math.comb calculation expanded both representations to disjoint triples, asserted each count, and checked 484 completed triples, none in the old first-index [4,17) coverage.

New count 8,935,472; prior radius-twelve count 2,704,156; total 11,639,628 of 30,421,755; remaining 18,782,127. No radius-twelve-wide conclusion. Exact remaining shards are the 30 triples 0<=j<k<t<=6. These comprise counts by third index t=2,3,4,5,6 of 2,042,975; 3,922,512; 4,903,140; 4,974,200; 2,939,300. Split by fourth index or deeper if needed. The four attempted two-index second=4 runs had no terminal count or captured exit. Ten attempted third=6 runs had no terminal count (nine captured timeout 124 when inspected); these get NO coverage credit.

Radius-12 AC-vs-existing DFS control: changing only the randomized control loop radius from 6..11 to 12..12 gives 112 controls, 12 positive corner-only assignments, 100 negative, oldnodes=19828 acnodes=4501 mismatch=0. Exit 0. Log SHA256 cb2d643fe300e4618b4738ccbc60b86172950ae6896a01d1199710007d542f71. This is not a new independent cellwise equivalence claim; it compares the two already established corner routines, whose independent cellwise control is preserved in the preceding receipt.

## Complete terminal records
All following lines correspond to captured exit 0; hash is raw log SHA256.
j0-10-18 all=31824 hit=17109 corner=17109 rootpass=0 acnodes=17109 revise=0 nodes=0 success=0 1e94ae24e51a647e93cb4a5a2876e39e8a7cf94cca3f5518302f6504bb7fa4ad
j0-5-10 all=1320254 hit=711375 corner=711375 rootpass=8169 acnodes=42889836 revise=183701078 nodes=175342 success=0 82c98ce0a95abe8736078635801da52812e9a5b26c6c047b6236eb18dd169311
j1-10-18 all=31824 hit=17173 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 59397fd204f0db16585fe2a9e17073023dc1aca0061448b02dd77be4e029ed6e
j1-5-10 all=1320254 hit=733224 corner=449193 rootpass=11035 acnodes=51383109 revise=216981619 nodes=128673 success=0 f31bf854e26d05c216b8a9f1139fc217c2e157f2ffcf3da3e53609198b95d1da
j2-10-18 all=31824 hit=18032 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 90660cddc105d9b6d49d5b42a4973bdf679995c8c1b27325093ae157912868e9
j2-5-10 all=1320254 hit=821079 corner=111898 rootpass=10941 acnodes=25139864 revise=131813626 nodes=118738 success=0 b93f7419160bb791cbdf763499c5708e04f2e356a81a888ead3be4dbf9e985e4
j3-10-18 all=31824 hit=28393 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 7597be8239271fa7c277386a4c9ca77f27d0bb32be0afd7ac68e3f6f5bd1284c
j3-5-10 all=1320254 hit=984188 corner=74568 rootpass=7745 acnodes=90325405 revise=345353167 nodes=73594 success=0 d78db4ba6ed6a6cdab7c957b7494b75781f5da214fdd6b3c2c9c06abe1457350
p0-1-10-19 all=43758 hit=19666 corner=19666 rootpass=0 acnodes=67507 revise=91327 nodes=0 success=0 f84e54b18517f4e148ba606ab26b3af6a3566fc95d1430300a12b183837f52c5
p0-1-7-10 all=308958 hit=103546 corner=103546 rootpass=0 acnodes=284047 revise=691502 nodes=0 success=0 23725fbece246957c8bbf61e4a8d3d3de6121ef2415a0b33c1c1e121f70f8224
p0-2-10-19 all=43758 hit=21184 corner=21184 rootpass=125 acnodes=357960 revise=1544337 nodes=750 success=0 e864e8cc5743aaabd028f3cd512851aec6ba09e07af166f8a605a4e59fc545b1
p0-2-7-10 all=308958 hit=117668 corner=117668 rootpass=489 acnodes=2916018 revise=11564986 nodes=2934 success=0 fee55b4e23c63a04feabf765059f9dd901740b8eb58a2830fcccd57102ad1ebe
p0-3-10-19 all=43758 hit=36575 corner=36575 rootpass=52 acnodes=718076 revise=1959193 nodes=624 success=0 c2cddc9024e0ba93b7747ca01d3b05453fde571c0518c15e08af09a48fb670b2
p0-3-7-10 all=308958 hit=230394 corner=230394 rootpass=169 acnodes=8161062 revise=21957842 nodes=2028 success=0 d3de7ce080d8783528187539d201a17304bcc3f5995bd09ba74b32fa04512f57
p0-4-10-19 all=43758 hit=36575 corner=36575 rootpass=0 acnodes=36575 revise=0 nodes=0 success=0 07525f29d06c3f293ca65199740119e5290c93b7073be8c1d2c45b6e48e11441
p0-4-7-10 all=308958 hit=230394 corner=230394 rootpass=0 acnodes=230394 revise=0 nodes=0 success=0 4d14d1f044cffdc5637b3e4fab80e1aaf6078b8a8ff3506eb56461d95343dfdd
p1-2-10-19 all=43758 hit=21393 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 68d4f42b05716c30d6fab8d350441059d67161bc5265bce6bc7cfb329ba907db
p1-2-7-10 all=308958 hit=122135 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 cb1e301d7c913df1472e003a9cd3c7bb1157be2a1a39b630e50349373d6a1f64
p1-3-10-19 all=43758 hit=36180 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 e74e1a6c59247421e7dfebec067d88d1b2d57c7e2f305b0a6d758b2365244e70
p1-3-7-10 all=308958 hit=223939 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 9c58db2b6c49e287ec0c82c0da58972c49d1856ef9a1704815bde589da786bb3
p1-4-10-19 all=43758 hit=36180 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 10493257e5dfd317d68c1d5121086ad3b29078c2f2643320295700d877b13e45
p1-4-7-10 all=308958 hit=223939 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 64faac2402abca085d93abccad83704bcbab06d7d0bff27dbf241152bc5f2970
p2-3-10-19 all=43758 hit=38502 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 411dcd8e8e736c712f1858dc80e5a9e3f6c1d7566532fa30cbe0b06078cb77b7
p2-3-7-10 all=308958 hit=249192 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 574aa8ec2680563c2d8778cba745b947bc7f67f6fb93bf75abc11968170ddce6
p2-4-10-19 all=43758 hit=38502 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 97faf403a5dfd58274f84f6e039f8c9e61601c8bc8443a92b534ecb2b66fcef5
p2-4-7-10 all=308958 hit=249192 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 e2b1471882e83b689589050d871362b62f298a54c2013a5f675bdae04e268036
p3-4-10-19 all=43758 hit=35916 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 0fb4210bcf26f1d0facb8270674dc76b52b8d97bdcbf26a6954b6c552cb744ee
p3-4-7-10 all=308958 hit=217580 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0 2e5bf6cefe0c7242dc41fee020c28105df28de2278b2a60d77d7cd922c4faae7

## Positive-direction computation
Independent of the deletion search, heuristic coordinates for all 32 labels on the fixed 198-square improve from 1932 uncovered cells in the initial 28-tile packing to 103 uncovered cells, with 103 cells covered twice and 39101 distinct cells covered. All rectangles in bounds with correct dimensions, label set unchanged, total tile area exactly 39204. The cell counts were independently computed in Python for all 20 final seed layouts. No multiplicity exceeds 2 in any of these final layouts. This is only a near placement, not a tiling. It is not a counterexample or proof of the original problem.

The exact objective is E=sum_{i<j}|R_i intersect R_j| = sum_{cells} m(c)(m(c)-1)/2. Since sum m(c)=39204, uncovered cell count is sum_{c:m(c)>0}(m(c)-1). E is at least that count and E=0 iff every cell is covered exactly once. Proposals use integer translations, contact alignments, rotations, and two-tile exchanges. Metropolis acceptance is heuristic; no negative result is inferred. On each improvement, the C++ code independently reconstructs the entire integer cell array and asserts the exact energy and area. The original v1 seeds 52..55 (2M steps each) reached pair overlap 460,793,789,466. Seed 52 was reproduced byte for byte after reconstruction of v1 (SHA256 13770403a49018536b8b9304498ce86df518c3b482cd772e6d35f4446df6dcb4; log e758440dc2025a7dded99a70e6b3fa3917b453df0d13ccfd64da8af7742d85a6). V2 source 7b6f76e91261e4044494fce77b05d6bb32ff4599, blob 833074447402ca46af2e8de10827d1e7ac231b05, SHA256 7cbd21aac96c8930a364a97ad1f84bff8d9421dfbcbc1c77fc022d12c0bf523b, was read back identically. Its commands are ./constructive seed steps restart.txt peak with the following sequence:
- seeds 56..59, 4M steps each, restart best52.txt, peak 15,25,35,45; energies 266,210,266,196.
- seeds 60..63, 4M steps each, restart best59.txt, peak 8,13,18,23; energies 140,128,154,152.
- seeds 64..67, 4M steps each, restart best61.txt, peak 4,8,12,16; energies 112,107,118,112.
- seeds 68..71, 8M steps each, restart best65.txt, peak 4,16,28,40; energies 103,107,107,107.
All these processes captured exit 0. Best seed68 at iter=3751501, coordinates in n52-best103.txt (071050c1badc05162922d33cccb2a5916691b654, blob dcc1ca659ec458e5cf1c951cfdabc147a70e9fb7, SHA256 1407f461b6762ecfa30ac600ba2876bfa0145f8fa117f350650c6ba20a6dba71). Continue this constructive route independently of parent N48. The final candidate must have E=0 and must be combined with a verified complementary board, then checked against the exact upstream Lean statement.

Eight bounded SciPy HiGHS repair feasibility runs (best65: 8 fixed,16 fixed,8 small,12 all; best68: 24 all,40 all,24 small,40 fixed) reported infeasible; these are solver statuses, not certified exhaustive exclusions. The model uses integer starts and orientation bits, one of four separating orders for every pair, tight big-M from variable bounds, and both board containment inequalities. Small mode fixes orientations for n>28; fixed mode fixes all; all permits both orientations. A positive 16-square control with seven known rectangles, radius 3 and all rotations, returned a valid exact witness and cellwise reconstruction. No official Lean proof or new canonical filing is justified by these results.
