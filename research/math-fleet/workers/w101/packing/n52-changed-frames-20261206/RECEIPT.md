# N52 changed corner and perimeter sets — 2026-12-06

Scope: original W101 86-hole, 32-label 198-square complement; seed blob 9bf6eda9880f562574e7162056756890a7301967. The old relocation, contact-order and original-frame searches were not repeated.

Every corner tile meets exactly two sides and every other boundary tile exactly one. With B the boundary labels and C the four corner labels, 4*198 - sum(B) - sum(C) - 4 equals the number of noncorner edge tiles whose long side is on the perimeter. It must belong to [0,10]. For each remaining C, take the least label first and identify cyclic reversal, leaving three orders. For every orientation the four edge lengths must be filled by disjoint subsets with individual sums of n or n+1. Two independent arithmetic algorithms agree on all one-swap candidates.

**Complete changed-corner result.** All 40 exchanges between the four original corner labels {40,43,47,51} and the ten noncorner boundary labels, keeping the entire original boundary set, are excluded. 22 fail the perimeter sum; eight more have no four-side partition; ten have 73 oriented cases and 220 side partitions. Exact ordered boundary enumeration (both orientations, no overlap) produced 69,054 frames, independently reproduced by subset/permutation interval enumeration. Exact scan-line condition rejected 15,199; unrestricted integer corner recursion rejected 53,808 on first pass; 47 capped cases were individually replayed to rejection. 73+47 processes captured exit zero. 3,442,007 initial and 323,048 replay recursive visits. All 73 orientation counts and line counts agree independently. Positive 16-square control found a 256-cell tiling, independently cell checked. Thus any successful tiling retaining the 14 boundary labels must change at least two of the original four corner labels (including the original fixed-corner exclusion from 8a1c2f09f8f0cb63a5ac4490d9583a3d9aa95ee1).

**Distinct incomplete boundary-exchange search.** Keep original four corners, exchange exactly one of 10 noncorner boundary labels with one of 18 interior labels. Of 180 sets, 152 fail perimeter arithmetic and nine more have no side partition. Nineteen sets have 214 oriented cases and 795 partitions, independently confirmed. Completed rows 0..13 and 15 only: 51,408 physical frames; 10,422 line failures + 40,814 exhaustive failures = 51,236 exclusions. 172 frames unknown. Four processes interrupted without captured exit and 195 rows not started; no credit. 7,908,446 nodes in completed rows. Independent interval enumeration reproduced every completed row. Preserve exact index domain; resume rows 14,16..213 plus 172 UNKNOWN frames from completed rows. Decode boundary-unknowns.json.gz.b64 as gzip JSON array of [row,frameID,coordinateText]; replay with replay.cpp (which reconstructs remaining inventory from used labels). Never count interrupted outputs as complete. No positive witness.

**Wider arithmetic census.** With the same boundary set, all changed four-corner sets yield 172 possible sets, 2545 oriented cases, 13503 labeled side partitions. Only one-corner exchanges have complete geometric verdicts. Additional sets with two or more changed corner labels remain candidate domains.

Native commands: g++ -O3 -std=c++17 newframe.cpp -o newframe; ./newframe control; python census.py; filter candidates.json for |C intersection original C|=3 preserving order and write c+[r,k] to swap.txt. For each zero-based row i execute ./newframe i 5000 swap.txt, capture stdout/stderr and exit. Replay UNKNOWN frames with g++ -O3 -std=c++17 replay.cpp -o replay; ./replay frame.txt 1000000. For other boundary sets python boundary_census.py and g++ -O3 -std=c++17 boundary.cpp -o boundary; ./boundary i 5000 boundary-candidates.txt. The executed source Git blobs are newframe.cpp 31fbc538506374177cfa3bae26e0864207d448bc, boundary.cpp 901921ccad5091228a04e278df75a960ebe407a4, census.py 5c172fc2c841196d2d9a8fb1b5a4fecc539ab43b, boundary_census.py 71ae9cbd36f4302800cd28e3f62caa68b7d1ed2a, replay.cpp 654e771282efc5ed7ff120dfc60873345b549c46. All were remotely read back against the locally executed files. Independent audit.py SHA256 de919addebc830057d9f2cf66785dad8869678963cbf15ad6f152e57373d0fdc; boundary-audit.py e932d6dfde7427af98a8916861bd892b597b51d99a86223e5664bd443eed97f5. Exact candidate input hashes swap.txt d09ac376bfc873500f5cdd7589d0cda26b518cbe40c60ec260e2d5cb74ad5f8c; boundary-candidates.txt af1da4426c94e2b5406364c1ce07ae7f758c0017a19e2778593ebe866da57778. Full original local ZIP (including raw logs, audits, source, counts and exits) SHA256 82eace5745fb1b0974c62ea40812b71695a41d2aaced648187bf5e71e3939b0b; archive delivered to user separately. No Lean compiler available.

Completed boundary rows (idx,tried,linebad,pass,failed,unknown,nodes,solved), exits all 0:
0,264,0,264,264,0,33463,0
1,264,0,264,264,0,60450,0
2,384,72,312,312,0,105534,0
3,216,24,192,192,0,15594,0
4,504,120,384,384,0,126080,0
5,192,0,192,192,0,91658,0
6,9440,2030,7410,7410,0,651054,0
7,8896,1696,7200,7172,28,1072551,0
8,1792,232,1560,1543,17,449518,0
9,1136,32,1104,1097,7,233842,0
10,9440,2030,7410,7410,0,1098395,0
11,8896,1696,7200,7126,74,1898276,0
12,1792,232,1560,1528,32,717805,0
13,1136,32,1104,1090,14,364941,0
15,7056,2226,4830,4830,0,989285,0

Canonical snapshot 442050f676f079099e93884bad0ae1140ec97e01. R1 prerequisite physically present blob b07d4e2eddfa1a7713bb196003e7c4c083f3cd43; R1.H2 absent, R2 and R2.H1 absent, W404 H3 absent, W406 R1 and W854 H1 queried absent. Existing #177886 #179310 #193210 #193849 and competing #207836 all open unmerged. W406 47669148743 bounded_compact queued, 47669464782 queued, W844 47663260233 queued, W854 47663164370 47665776718 47667467444 queued. Direct signed site unavailable. No new canonical landing or Lean verdict. Author-body handoff left unchanged because CLI unavailable. Preserve existing registry ownership (rev3404) and signing routes. This is scoped computational mathematics, not a registered proof or global inventory exclusion.
