# Fixed N52 integer-cell repair: complete radius ten, partial radius eleven

Executed December 6, 2026 UTC. Scope is the existing 198-by-198 fixed allocation of 32 labels, with 28 placed tiles and four absent (10, 13, 19, 35). No claim about other allocations, real-coordinate packings, or the original root is made. This is a kernel-independent exhaustive computation.

## Soundness and provenance

Prior complete radii 0–9: fb4848efa84f36fd66e4002fbbac83a927f38bed. Use the corrected all-label gap-contact proof 52ab156b803329e16fa2e53e4cdbd83990becc1e, not the earlier missing-label-only argument. The new initializer independently scans both orientations and every position for all 32 labels in each of the seven original gap components, then checks the subset sums of all fitting labels. Each gap's area is unattainable if its adjacent rectangles remain fixed.

The new filter records the 99 possible initial constrained corners of the free region (including corners on board exterior). A corner activates exactly when the center is free and its two perpendicular neighbors are blocked. The precomputed placement options enumerate every label and both orientations anchored at that corner; each option carries the set of original tiles whose deletion is necessary for the placement and the label to be available. Every full completion induces a joint assignment of placements covering all activated corners. These placements must have disjoint interiors and distinct labels, but one placement may cover multiple corners. The joint search selects an uncovered corner, enumerates all available placements, deletes corners covered by the chosen placement, and removes from remaining options every placement of the same label or overlapping the chosen placement. It returns true only after all corner constraints are covered. This is a necessary condition, not a full tiling criterion. Bit masks cache exactly the geometric conflicts. The component-area allocation filter and exhaustive dynamic free-cell corner search then check every survivor, as in the previous MRV solver. Each final branch removes one available label and its cells.

For a deletion subset R of size r, the enumeration partitions by the least deleted tile index j. The range [lo,hi) covers exactly sum_{j=lo}^{hi-1} binomial(27-j,r-1) subsets; every shard asserts its cumulative count. For r=10, [0,1), [1,2), [2,3), [3,4), [4,19) form a complete disjoint partition. For r=11 only [5,18) is complete. The earlier unoptimized radius-10 head run and the attempted radius-11 head runs timed out before their first completed-shard marker. No completed-shard or negative claim is made for those interrupted searches.

## Executed source identity

- Source commit 78b6549ff8e95414c5e8fa3467eefd00786e470d, radius10-root-corner.cpp, Git blob 25d1d988c724e32881c0f6be226497fcae4bdf47, SHA256 d20a68252d555fbc5d11df0d48f8acb9263aec8aa669f67a7bd9c844617ec613, 11473 bytes.
- Control commit 176d54f7b79f5c35f1455313cfea531e046aad85, radius10-root-controls.cpp, blob 17774b1be35f9f54525a162812fe31090b90943b, SHA256 6bc3d4403966ea83c42a99f190b069f8106b930a8b46f55e59e8b3b20832ef31.
- Both remote blobs were read back and matched local git hash-object.
- g++ (Debian 14.2.0-19) 14.2.0, x86_64.
- Compile: g++ -std=c++17 -O3 -Wall -Wextra radius10-root-corner.cpp -o fast; g++ -std=c++17 -O3 radius10-root-controls.cpp -o root-controls. The control translation unit renames the solver main to include the code; that renamed function is never called.
- Commands: ./fast 0; ./root-controls; ./fast 10 0 1; ./fast 10 1 2; ./fast 10 2 3; ./fast 10 3 4; ./fast 10 4 19; ./fast 11 5 18.

The 10,000 cellwise single-corner checks agreed (6,573 positive). A second implementation independently reconstructs free cells, enumerates corner placements by explicit per-cell occupancy, and recursively checks joint geometry without the precomputed removal-mask or conflict tables. It agreed on 212 instances (12 positive root-only assignments and 200 negative). These are controls for the necessary predicate, not complete positive tilings. All completed radius ten and radius eleven tail processes exited zero.

## Counts

Radius ten: 13,123,110 deletion subsets, 5,738,810 gap-contact survivors, 2,138,478 individually feasible corner survivors, 423 jointly compatible root-corner survivors, 421 exact area survivors, 123,100,175 joint-search nodes, 3,760 final geometric nodes, zero repairs. Total radii 0–10: 24,821,333 subsets. Hence any repair of this fixed integer-cell packing needs at least 11 original labels repositioned.

Radius eleven [5,18): 1,352,078 of 21,474,180 subsets, 728,484 gap-contact survivors, 60,824 single-corner survivors, 905 joint-corner and area survivors, 216,514,161 joint-search nodes, 6,491 geometric nodes, zero repairs. Remaining radius eleven [0,5): 20,122,102 subsets. No global radius-eleven exclusion.

## Raw outputs

All successful initialization stderr (same for each run):

    gap 149 eligible 1 4 7
    gap 1047 eligible 1 4 7 10 11 12 13 16 19 22
    gap 288 eligible 1 4 7
    gap 50 eligible 1 4
    gap 84 eligible 1 4 7
    gap 290 eligible 1 4 7 10 11
    gap 24 eligible 1 4
    root constraints 99 rules 33

fast10-0.log SHA256 47b1331d49e0f534bff9f143f7858c3bd9626c79371d088f028451a279c0f7d3

    radius=10 first=0 all=4686825 hit=1766028 corner=1766028 rootpass=75 rootnodes=37326257 area=75 nodes=1065 success=0

fast10-1.log SHA256 87bbefa164bbac27f566fc577188d1743d79b10b10fd7fdf0576b1fea5000f57

    radius=10 first=1 all=3124550 hit=1334915 corner=318134 rootpass=160 rootnodes=38939543 area=158 nodes=1058 success=0

fast10-2.log SHA256 0739b300a20cdfa1d7d07ee95445a993e3c66708b2c773a5ac6dbcb88e4953ff

    radius=10 first=2 all=2042975 hit=1016437 corner=16594 rootpass=65 rootnodes=21101119 area=65 nodes=644 success=0

fast10-3.log SHA256 3466c2d0aaa595f0452e3f87aab807c9f2170c9b5e51eea4c4e361f1278da830

    radius=10 first=3 all=1307504 hit=667599 corner=8120 rootpass=62 rootnodes=21989903 area=62 nodes=560 success=0

fast10-tail.log SHA256 fade9eddc4c3dfa4439ff99c04d694f2fc4cd8d1416922ae39c176f1d2d1e21a

    radius=10 first=4 all=817190 hit=452967 corner=6189 rootpass=14 rootnodes=1753352 area=14 nodes=87 success=0
    radius=10 first=5 all=1314610 hit=640100 corner=11450 rootpass=50 rootnodes=2650553 area=50 nodes=369 success=0
    radius=10 first=6 all=1608540 hit=834646 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=7 all=1776500 hit=883796 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=8 all=1868878 hit=914629 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=9 all=1917498 hit=934365 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=10 all=1941808 hit=944082 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=11 all=1953248 hit=949374 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=12 all=1958253 hit=952003 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=13 all=1960255 hit=953201 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=14 all=1960970 hit=953633 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=15 all=1961190 hit=953779 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=16 all=1961245 hit=953822 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=17 all=1961255 hit=953831 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0
    radius=10 first=18 all=1961256 hit=953831 corner=29602 rootpass=61 rootnodes=3743353 area=61 nodes=433 success=0

fast11-tail.log SHA256 7a1c1d31e3371510e7c9035bad18fe9338a32b9d0285fb4f72de05eec711166c

    radius=11 first=5 all=646646 hit=313731 corner=18152 rootpass=579 rootnodes=39137329 area=579 nodes=4567 success=0
    radius=11 first=6 all=999362 hit=580700 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=7 all=1184118 hit=650735 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=8 all=1276496 hit=689937 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=9 all=1320254 hit=711375 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=10 all=1339702 hit=721124 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=11 all=1347710 hit=725635 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=12 all=1350713 hit=727517 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=13 all=1351714 hit=728212 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=14 all=1352000 hit=728420 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=15 all=1352066 hit=728473 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=16 all=1352077 hit=728483 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0
    radius=11 first=17 all=1352078 hit=728484 corner=60824 rootpass=905 rootnodes=216514161 area=905 nodes=6491 success=0

fast-control.log SHA256 0b233df648d55142b6a9ee0cb868984630c3f8096b72f06b4950c30cf8acf554

    controls 10000 positives 6573 mismatches 0

root-controls.log SHA256 7f67d1638ed54da62eaa288e75777d4ac74328e6cfe268f0735861dade689761

    independent joint corner controls 212 positive 12 negative 200 mismatches 0

No Lean toolchain or stock theorem check was run for this result. Do not file it as an original root proof.
