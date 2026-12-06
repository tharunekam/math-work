# Exact arbitrary-pose repair exclusion for the 86-hole N52 seed

2026-12-06. Independent cleanup lane, MO314229, original 32-label side-198 inventory 0xfff9e4f249e49. This is a different seed from the old 28-fixed geometry: no previously completed old radius-12 searches were repeated.

**Result:** all 14,466,072 eligible deletion sets of cardinality at most 12 have no completion; any successful repair of this particular configuration must change at least 13 of its 32 rectangle poses. Both rotations and all integer coordinates allowed for deleted labels. This is not a global inventory exclusion, a whole-prefix witness, or a Lean theorem.

Seed: n52-86-hole-seed.txt, blob 9bf6eda9880f562574e7162056756890a7301967, SHA256 d3cea513d5d12fa063ed00911766e5a50e566b0d94afbb8e4c055d021a15f9d4. Independent cell replay: 39,032 singly covered, 86 uncovered, 86 doubly covered. Total area 39,204. Thus the prior wording "disjoint packing" is inaccurate. Six overlap edges by label: (16,12),(40,34),(45,25),(49,37),(10,46),(13,45).

## Exact mathematical justification
A set R of changed labels must cover every overlap edge: otherwise the two unchanged rectangles would still intersect. Enumerate the 11 incident vertices by increasing seed index, with 21 isolated vertices. For each incident submask s covering all edges and each k, extend by every (k-popcount(s))-subset of the isolates. These sets are unique, and all eligible sets occur. Independent Python counts enumerate the 2^11 incident masks and use exact binomial counts for isolate choices.

For each cell z let C(z) be the bitmask of original rectangles covering z, with a separate undeletable wall bit outside the board. A cell is free iff C(z) & ~R = 0. If a free cell has blocked perpendicular neighbors a,b, its covering tile has the corresponding corner at z. Precompute only triples for which each neighbor has a bit outside C(z); no other triple can activate. For each candidate tile orientation and anchored position, compute the mask of every original rectangle it intersects, union its own label. The candidate can be used only if the entire requirement mask is contained in R. Discard a requirement that necessarily frees a blocked neighbor, and discard supersets of an existing smaller requirement; this preserves existence of an eligible candidate. If any activated corner has no eligible option, no completion is possible. For masks surviving this necessary test, use the original exhaustive dynamic corner search on the exact residual, branching on all available labels and both orientations at a forced corner. A successful branch must cover every residual cell with every deleted label, and every solution is retained by each branching step.

The precomputed predicate agrees with direct cell-by-cell dynamic corner evaluation on 500 unique deterministic cover masks (268 pass), repeated identically across shards. The earlier near-repair routine also passed its 32 one-tile positive and one negative control.

## Source and command identity
g++ Debian 14.2.0-19, -O3 -std=c++17, assertions enabled.
- n52-near-repair.cpp blob 713521b104fa67cabf38d97f09e962b6f58fbb30 (existing exact source, locally named near_repair.cpp)
- radius11-ac.cpp blob a4808939eb5b10cabccbdbca68a2642aa77dfec7 (existing exact dependency)
- overlap_corner.cpp blob 8b1a62cedccf7ec08f33689dcee7049e3e35e949, SHA256 9477a4282680247aec6d70a0125f0162b496bb7f77f70c51f4bda82766371be2, commit b8845cd59bf57d8b01d64c08fbd4ace61eb81f95
- full_pose.cpp blob 9e110b9b6cb49460310f33a89bdd22e0ad0d1b01, SHA256 6b684e63429c5dff337f0ef75087b6ea733b18d531e968d278bb2c4b91c036d2, commit b0ab79ef7c434151ce76241c149883447d7b8bbe

Commands: compile the sources with the above flags, then `./near n52-86-hole-seed.txt 10`, `./overlap_corner n52-86-hole-seed.txt k lo hi` for the exact successful intervals below. Local seed filename candidate0.txt has identical bytes. All counted processes captured exit 0; no found coordinates. An earlier monolithic radius-11 process printed terminal counts but lacked an exit file; superseded by the eight independently completed shards. Timed-out ancestor shards are excluded, not counted twice. The complete local machine-readable receipt SHA256 is 08f395b9bd6d62eed771ee6e15eeac375b6f50278349b5bad8883fb9e1651f92.

## Completed counts and raw terminal output for k<=10

```
edges=6 minimal_covers=32 controls=33
radius=0 checked=0 found=0 cumulative_nodes=0
radius=1 checked=0 found=0 cumulative_nodes=0
radius=2 checked=0 found=0 cumulative_nodes=0
radius=3 checked=0 found=0 cumulative_nodes=0
radius=4 checked=0 found=0 cumulative_nodes=0
radius=5 checked=16 found=0 cumulative_nodes=16
radius=6 checked=416 found=0 cumulative_nodes=440
radius=7 checked=5176 found=0 cumulative_nodes=5844
radius=8 checked=41048 found=0 cumulative_nodes=49918
radius=9 checked=233121 found=0 cumulative_nodes=308094
radius=10 checked=1009824 found=0 cumulative_nodes=1464012
```
Exit 0. 1,289,601 eligible sets in total.

## Completed exact shard output (all exit 0)
Each row is the exact terminal stdout, no stderr. 8+65 disjoint ranges; each radius partitions [0,2048) without gaps or overlaps. Radius 11: 3,469,586 masks, 639,907 corner survivors, 1,282,494 nodes. Radius 12: 9,706,885 masks, 2,200,179 corner survivors, 4,441,897 nodes.

```
radius=11 range=[0,256) incident=11 corners=137 controls=500 controls_pass=268 tested=411103 screen_pass=106951 nodes=215292 found=0
radius=11 range=[256,512) incident=11 corners=137 controls=500 controls_pass=268 tested=547239 screen_pass=136255 nodes=272951 found=0
radius=11 range=[512,768) incident=11 corners=137 controls=500 controls_pass=268 tested=547239 screen_pass=88832 nodes=177794 found=0
radius=11 range=[768,1024) incident=11 corners=137 controls=500 controls_pass=268 tested=719026 screen_pass=108814 nodes=217680 found=0
radius=11 range=[1024,1280) incident=11 corners=137 controls=500 controls_pass=268 tested=242802 screen_pass=53642 nodes=107848 found=0
radius=11 range=[1280,1536) incident=11 corners=137 controls=500 controls_pass=268 tested=307923 screen_pass=65125 nodes=130303 found=0
radius=11 range=[1536,1792) incident=11 corners=137 controls=500 controls_pass=268 tested=307923 screen_pass=37088 nodes=74226 found=0
radius=11 range=[1792,2048) incident=11 corners=137 controls=500 controls_pass=268 tested=386331 screen_pass=43200 nodes=86400 found=0
radius=12 range=[0,64) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[64,128) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[128,192) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[192,208) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[208,212) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[212,216) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[216,217) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[217,218) incident=11 corners=137 controls=500 controls_pass=268 tested=116280 screen_pass=39300 nodes=80280 found=0
radius=12 range=[218,219) incident=11 corners=137 controls=500 controls_pass=268 tested=116280 screen_pass=40108 nodes=84423 found=0
radius=12 range=[219,220) incident=11 corners=137 controls=500 controls_pass=268 tested=54264 screen_pass=15693 nodes=31804 found=0
radius=12 range=[220,224) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=36408 nodes=78283 found=0
radius=12 range=[224,240) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[240,244) incident=11 corners=137 controls=500 controls_pass=268 tested=286824 screen_pass=93159 nodes=190733 found=0
radius=12 range=[244,248) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=35868 nodes=72607 found=0
radius=12 range=[248,252) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=36090 nodes=72668 found=0
radius=12 range=[252,256) incident=11 corners=137 controls=500 controls_pass=268 tested=46683 screen_pass=10860 nodes=22172 found=0
radius=12 range=[256,320) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[320,384) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[384,448) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[448,452) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[452,456) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[456,460) incident=11 corners=137 controls=500 controls_pass=268 tested=286824 screen_pass=93940 nodes=190031 found=0
radius=12 range=[460,464) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=36068 nodes=73904 found=0
radius=12 range=[464,480) incident=11 corners=137 controls=500 controls_pass=268 tested=175560 screen_pass=46950 nodes=94840 found=0
radius=12 range=[480,481) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[481,482) incident=11 corners=137 controls=500 controls_pass=268 tested=116280 screen_pass=38768 nodes=77796 found=0
radius=12 range=[482,483) incident=11 corners=137 controls=500 controls_pass=268 tested=116280 screen_pass=38801 nodes=78664 found=0
radius=12 range=[483,484) incident=11 corners=137 controls=500 controls_pass=268 tested=54264 screen_pass=15506 nodes=31103 found=0
radius=12 range=[484,488) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=35858 nodes=71953 found=0
radius=12 range=[488,492) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=35944 nodes=72029 found=0
radius=12 range=[492,496) incident=11 corners=137 controls=500 controls_pass=268 tested=46683 screen_pass=10840 nodes=21806 found=0
radius=12 range=[496,512) incident=11 corners=137 controls=500 controls_pass=268 tested=235543 screen_pass=60001 nodes=120452 found=0
radius=12 range=[512,576) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[576,592) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[592,608) incident=11 corners=137 controls=500 controls_pass=268 tested=415701 screen_pass=83440 nodes=168332 found=0
radius=12 range=[608,624) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[624,628) incident=11 corners=137 controls=500 controls_pass=268 tested=286824 screen_pass=62090 nodes=124784 found=0
radius=12 range=[628,632) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=21097 nodes=42254 found=0
radius=12 range=[632,636) incident=11 corners=137 controls=500 controls_pass=268 tested=128877 screen_pass=21109 nodes=42242 found=0
radius=12 range=[636,640) incident=11 corners=137 controls=500 controls_pass=268 tested=46683 screen_pass=5390 nodes=10810 found=0
radius=12 range=[640,704) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[704,720) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[720,736) incident=11 corners=137 controls=500 controls_pass=268 tested=175560 screen_pass=46950 nodes=94860 found=0
radius=12 range=[736,752) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[752,768) incident=11 corners=137 controls=500 controls_pass=268 tested=235543 screen_pass=60001 nodes=120456 found=0
radius=12 range=[768,832) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[832,848) incident=11 corners=137 controls=500 controls_pass=268 tested=415701 screen_pass=83359 nodes=167461 found=0
radius=12 range=[848,864) incident=11 corners=137 controls=500 controls_pass=268 tested=175560 screen_pass=26499 nodes=53052 found=0
radius=12 range=[864,880) incident=11 corners=137 controls=500 controls_pass=268 tested=591261 screen_pass=109680 nodes=219716 found=0
radius=12 range=[880,896) incident=11 corners=137 controls=500 controls_pass=268 tested=235543 screen_pass=32851 nodes=65726 found=0
radius=12 range=[896,960) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[960,1024) incident=11 corners=137 controls=500 controls_pass=268 tested=547239 screen_pass=136255 nodes=272955 found=0
radius=12 range=[1024,1280) incident=11 corners=137 controls=500 controls_pass=268 tested=715540 screen_pass=190087 nodes=388240 found=0
radius=12 range=[1280,1344) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[1344,1408) incident=11 corners=137 controls=500 controls_pass=268 tested=0 screen_pass=0 nodes=0 found=0
radius=12 range=[1408,1472) incident=11 corners=137 controls=500 controls_pass=268 tested=411103 screen_pass=106726 nodes=214456 found=0
radius=12 range=[1472,1488) incident=11 corners=137 controls=500 controls_pass=268 tested=175560 screen_pass=46784 nodes=93835 found=0
radius=12 range=[1488,1504) incident=11 corners=137 controls=500 controls_pass=268 tested=59983 screen_pass=13312 nodes=26660 found=0
radius=12 range=[1504,1520) incident=11 corners=137 controls=500 controls_pass=268 tested=235543 screen_pass=59989 nodes=120100 found=0
radius=12 range=[1520,1536) incident=11 corners=137 controls=500 controls_pass=268 tested=76153 screen_pass=16170 nodes=32356 found=0
radius=12 range=[1536,1600) incident=11 corners=137 controls=500 controls_pass=268 tested=304437 screen_pass=47614 nodes=96028 found=0
radius=12 range=[1600,1664) incident=11 corners=137 controls=500 controls_pass=268 tested=411103 screen_pass=59350 nodes=118778 found=0
radius=12 range=[1664,1728) incident=11 corners=137 controls=500 controls_pass=268 tested=106666 screen_pass=24160 nodes=48836 found=0
radius=12 range=[1728,1792) incident=11 corners=137 controls=500 controls_pass=268 tested=136136 screen_pass=29482 nodes=59016 found=0
radius=12 range=[1792,2048) incident=11 corners=137 controls=500 controls_pass=268 tested=1266265 screen_pass=197622 nodes=395396 found=0
```

## Distinct constructive full-pose experiment
Four independent seeds 1101,1102,1103,1104 each ran `./full_pose seed 20000 n52-86-hole-seed.txt 5000 12`. Every iteration calculates all integer positions in both orientations for the selected tile with exact summed-area costs and randomized sublevel sampling. All four processes exited 0, and each final output was `FINAL seed=SEED energy=86 requested_steps=20000`. Stderr each `profile_controls=3200 all_match`. 12,800 exact controls compared to direct pairwise intersection, all passed. Independent cell replay of all four printed layouts confirmed the unchanged 86-hole seed. No improvement and no global exclusion from this heuristic experiment. Next distinct search should change at least 13 poses, use simultaneous larger moves, or develop another construction.

## Publication check
Canonical snapshot a99fa6d063f74b03eccbc71e520836bfa1ce782a. Exact W406 R1, W844 first three, W854 four-slope H1, W101 R2/H1 and W404 H3 all returned 404 at this immutable ref. Positive control reductions/mo-314229.R1.lean blob b07d4e2eddfa1a7713bb196003e7c4c083f3cd43. Existing PRs 177886,179310,193210,193849,207836 all open/unmerged; earlier signed priority preserved. Registry c819b83ad8ea9de28a013a75b92f79c67e506daf holds W406 generation 2 to 13:53:58Z. W406 47 and 61 jobs queued; W854 repaired stock/modular/Windows jobs queued. Direct signed ledger unavailable; no status transitions or filings. No Lean compiler locally.
