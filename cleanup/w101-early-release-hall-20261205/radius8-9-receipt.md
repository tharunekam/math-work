# Fixed N52 radius-eight and radius-nine exact exclusion

2026-12-06 UTC. Scope: the fixed 198-square placement and unchanged 102-square from the previous radius-seven checker, not arbitrary N52 tilings. Source commit a1fa7cb3eeaf20db05d3ccc93bcb4b349f066873, Git blob 9167a17020a8fb9cc125a9efaf8bb4410b08a6ad, SHA256 9d211d2f8af82f1018918285c5d9eb0bfbce20c37c290891af1d3638927a4818. Remote source readback matches the executed local blob.

## Soundness of the new branch rule

A free cell with two blocked perpendicular neighbours must be a corner of the rectangle covering that cell. If the neighbour to its left is blocked, the cell must lie at the left edge of that rectangle, and similarly for right, above and below. Board exterior is blocked. Thus every completion uses one of the enumerated orientation and label choices at each such corner. A nonempty free region always has at least one such corner (take the lexicographically first free cell). The solver may choose any corner, particularly one with the minimum number of eligible placements. If any corner has no eligible placement, no completion exists. Every recursive step removes exactly the placed cells and one unused label; it terminates by decreasing label count. This is an exact exhaustive search, not a heuristic exclusion.

If no repositioned tile touches an original gap, that gap remains a separate component. A rectangle moved from elsewhere could still fill it. The all-label audit therefore considers each of the 32 labels allocated to the 198-square, including every initially placed rectangle. For each gap it enumerates both orientations and every possible integral lower-left cell, then tests the subset sums of the distinct labels that fit. None of the seven gap areas is attainable. Every valid repair must consequently move a rectangle adjacent to each original gap. The executable audit and its complete data are in `gap-contact-audit/`. The component-area test enumerates every disjoint allocation of remaining labels. These filters precede the corner recursion. The unchanged fixed inventory and integer-cell hypothesis are essential.

## Actual run

Compiler g++ (Debian 14.2.0-19) 14.2.0. Commands:

```sh
g++ -std=c++17 -O3 radius8-mrv.cpp -o radius8-mrv
./radius8-mrv 7
./radius8-mrv 8
./radius8-mrv 9 0 2
./radius8-mrv 9 2 20
g++ -std=c++17 -O3 control.cpp -o radius8-control
./radius8-control
```

All six commands after compilation exited 0 on the completed runs (the first unsharded radius-nine attempt timed out, superseded by the two disjoint complete runs). The first-index ranges 0..1 and 2..19 exactly partition all nine-element subsets of 28 placed rectangles. The binomial counts are asserted after every completed first-index range. The radius-seven control reproduces the previous exact gap-contact, area and exclusion totals. Independent cell-reference control tested every 8-of-16 cell mask for labels 1 and 2 at four translations, including bit-word seams and the board boundary: 51,480 controls, 440 positive, zero mismatches.

| radius | deletion subsets | contact | area | recursive nodes | successful repairs |
|---|---:|---:|---:|---:|---:|
| 7 (regression) | 1184040 | 159435 | 25750 | 31545 | 0 |
| 8 | 3108105 | 696961 | 157479 | 219931 | 0 |
| 9 | 6906900 | 2266379 | 690557 | 1135576 | 0 |

Combined with previous exact radii zero through seven, 11,698,223 deletion subsets have been excluded. Every integer-cell repair of this fixed allocation must reposition at least ten previously placed rectangles. This is not a Lean kernel theorem and not a global impossibility theorem.

## Raw output and SHA256

radius8-mrv.log: feaad4be313767ed09669bcaafeffc4104c6af44908ad8809d04efd1b85b28ba
```
radius=8 first=0 all=888030 hit=149299 area=26577 nodes=76971 success=0
radius=8 first=1 all=1545830 hit=285722 area=52962 nodes=113203 success=0
radius=8 first=2 all=2026530 hit=406289 area=76932 nodes=137616 success=0
radius=8 first=3 all=2372634 hit=504516 area=94791 nodes=155691 success=0
radius=8 first=4 all=2617791 hit=582256 area=108265 nodes=169331 success=0
radius=8 first=5 all=2788335 hit=611228 area=118949 nodes=180101 success=0
radius=8 first=6 all=2904615 hit=660550 area=137867 nodes=200319 success=0
radius=8 first=7 all=2982135 hit=670750 area=142510 nodes=204962 success=0
radius=8 first=8 all=3032523 hit=678644 area=146385 nodes=208837 success=0
radius=8 first=9 all=3064347 hit=686070 area=150909 nodes=213361 success=0
radius=8 first=10 all=3083795 hit=689810 area=152918 nodes=215370 success=0
radius=8 first=11 all=3095235 hit=692660 area=154832 nodes=217284 success=0
radius=8 first=12 all=3101670 hit=694583 area=156013 nodes=218465 success=0
radius=8 first=13 all=3105102 hit=695907 area=157131 nodes=219583 success=0
radius=8 first=14 all=3106818 hit=696468 area=157296 nodes=219748 success=0
radius=8 first=15 all=3107610 hit=696743 area=157404 nodes=219856 success=0
radius=8 first=16 all=3107940 hit=696892 area=157439 nodes=219891 success=0
radius=8 first=17 all=3108060 hit=696961 area=157479 nodes=219931 success=0
radius=8 first=18 all=3108096 hit=696961 area=157479 nodes=219931 success=0
radius=8 first=19 all=3108104 hit=696961 area=157479 nodes=219931 success=0
radius=8 first=20 all=3108105 hit=696961 area=157479 nodes=219931 success=0
```

radius9-first.log: d59edb5ed1fcd0f4b3d3bbf6e859ab1d6a08ae78b17d83789d8e329f26ad15c7
```
radius=9 first=0 all=2220075 hit=592685 area=151876 nodes=495642 success=0
radius=9 first=1 all=3782350 hit=1082925 area=287704 nodes=707436 success=0
```

radius9-tail.log: df950f3f1a2874ed742326a3eead2f127ddc3c205cd77f380f74f6602946be1a
```
radius=9 first=2 all=1081575 hit=403584 area=114139 nodes=122152 success=0
radius=9 first=3 all=1817046 hit=695956 area=193043 nodes=205382 success=0
radius=9 first=4 all=2307360 hit=910588 area=252032 nodes=267251 success=0
radius=9 first=5 all=2627130 hit=996321 area=294708 nodes=311300 success=0
radius=9 first=6 all=2830620 hit=1108093 area=352444 nodes=377731 success=0
radius=9 first=7 all=2956590 hit=1134304 area=368181 nodes=393468 success=0
radius=9 first=8 all=3032172 hit=1152621 area=380007 nodes=405294 success=0
radius=9 first=9 all=3075930 hit=1166586 area=390580 nodes=415867 success=0
radius=9 first=10 all=3100240 hit=1173737 area=395409 nodes=420696 success=0
radius=9 first=11 all=3113110 hit=1178316 area=399084 nodes=424371 success=0
radius=9 first=12 all=3119545 hit=1180980 area=400990 nodes=426277 success=0
radius=9 first=13 all=3122548 hit=1182464 area=402376 nodes=427663 success=0
radius=9 first=14 all=3123835 hit=1183066 area=402651 nodes=427938 success=0
radius=9 first=15 all=3124330 hit=1183317 area=402788 nodes=428075 success=0
radius=9 first=16 all=3124495 hit=1183420 area=402828 nodes=428115 success=0
radius=9 first=17 all=3124540 hit=1183454 area=402853 nodes=428140 success=0
radius=9 first=18 all=3124549 hit=1183454 area=402853 nodes=428140 success=0
radius=9 first=19 all=3124550 hit=1183454 area=402853 nodes=428140 success=0
```

mrv-regression7.log: 6a1450d4089ffa93bcb49b82f0c8e53803fcae8cf6fdd77db2da7e0afb88bf52
```
radius=7 first=0 all=296010 hit=26491 area=3048 nodes=7932 success=0
radius=7 first=1 all=526240 hit=53600 area=6445 nodes=12154 success=0
radius=7 first=2 all=703340 hit=79098 area=9814 nodes=15523 success=0
radius=7 first=3 all=837936 hit=103202 area=12549 nodes=18258 success=0
radius=7 first=4 all=938883 hit=123689 area=14508 nodes=20217 success=0
radius=7 first=5 all=1013496 hit=130463 area=16221 nodes=21930 success=0
radius=7 first=6 all=1067760 hit=146524 area=20493 nodes=26288 success=0
radius=7 first=7 all=1106520 hit=149235 area=21345 nodes=27140 success=0
radius=7 first=8 all=1133652 hit=151541 area=22118 nodes=27913 success=0
radius=7 first=9 all=1152216 hit=154397 area=23372 nodes=29167 success=0
radius=7 first=10 all=1164592 hit=155695 area=23890 nodes=29685 success=0
radius=7 first=11 all=1172600 hit=157861 area=24515 nodes=30310 success=0
radius=7 first=12 all=1177605 hit=157861 area=25010 nodes=30805 success=0
radius=7 first=13 all=1180608 hit=158700 area=25600 nodes=31395 success=0
radius=7 first=14 all=1182324 hit=159036 area=25649 nodes=31444 success=0
radius=7 first=15 all=1183248 hit=159224 area=25699 nodes=31494 success=0
radius=7 first=16 all=1183710 hit=159354 area=25715 nodes=31510 success=0
radius=7 first=17 all=1183920 hit=159435 area=25750 nodes=31545 success=0
radius=7 first=18 all=1184004 hit=159435 area=25750 nodes=31545 success=0
radius=7 first=19 all=1184032 hit=159435 area=25750 nodes=31545 success=0
radius=7 first=20 all=1184039 hit=159435 area=25750 nodes=31545 success=0
radius=7 first=21 all=1184040 hit=159435 area=25750 nodes=31545 success=0
```

Control stdout SHA256 71ac5d8f5ec2ce04b487539f4c02863a68975fc75cfb796f9e4f95296069e6a7:
```
controls=51480 positive=440 mismatches=0
```

No changes to W101 active branch, no upstream filing, no stock checker claimed.
