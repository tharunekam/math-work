# Fixed N52: complete radius eleven and partial radius twelve

Executed 2026-12-06 UTC, on the independent cleanup branch. This continues exactly the 198-by-198 board with 28 placed oblongs and missing labels 10,13,19,35, not the parent N48 or the paired-domino/electrical searches. Prior complete radii 0–10 and radius-eleven first-index range [5,18) are in 1d4b542d9eb47d81432f72f838bc0ef10502ede7. The corrected all-label gap proof is 52ab156b803329e16fa2e53e4cdbd83990becc1e.

## Mathematical justification

For every constrained corner cell of the initially free region, its covering rectangle in a completion must have that corner orientation, since each perpendicular neighboring cell is fixed or exterior. A completion induces one option per activated corner. Two chosen options must either describe the identical label, orientation and position, or describe disjoint rectangles with distinct labels. Therefore iteratively removing an option that has no compatible option in the current domain of any other active corner preserves every actual completion (induction on deletions). An empty domain proves infeasibility. The pairwise support relation is computed directly from rectangle coordinates and label equality. Branching on a minimum-domain corner exhausts its remaining choices, removes covered corners and conflicting options, then repeats propagation. Root success is only necessary, not sufficient. The final free-cell corner recursion enumerates both orientations of every unused label at a constrained corner, and each branch decreases the number of unused labels. A nonempty free region always has such a corner (e.g. its topmost leftmost free cell). It accepts only with no remaining free cells or labels. The component-area filter was deliberately omitted in the new solver, which cannot introduce a false rejection. Initial all-label gap component subset sums are independently checked before any pruning. Every gap's eligible label list exactly matches the corrected audit.

## Source and controls

- Solver commit 92deb18dbd68328c9d1dfc9733a25c89fe8299a1, blob a4808939eb5b10cabccbdbca68a2642aa77dfec7, SHA256 ffd70b7192b70c9e0236f7ceb135fcdba9e76b6552fa7853be42ae3e3f793113 (8596 bytes).
- Cellwise independent control commit 9f0560b269b2e28043cbf7b3c8efc0db112b3ed9, blob 99c1428831c1b1a66194ec050cc95b660384faaf, SHA256 b8e4d8c982993515eb2c403f2b969ca4f121c1d8487363680b521d60adc24fde.
- Both remote sources read back and matched the locally executed Git blobs.
- g++ (Debian 14.2.0-19) 14.2.0, x86_64. Compiled with g++ -std=c++17 -O3 -Wall -Wextra radius11-ac.cpp -o /tmp/radius11-ac and g++ -O3 -std=c++17 radius11-ac-controls.cpp -o /tmp/radius11-ac-controls. The independent translation unit renames main and warns about the unused renamed function's implicit return; that function is not called. Both control processes completed successfully.

Every initializer printed:
    gap 149 eligible 1 4 7
    gap 1047 eligible 1 4 7 10 11 12 13 16 19 22
    gap 288 eligible 1 4 7
    gap 50 eligible 1 4
    gap 84 eligible 1 4 7
    gap 290 eligible 1 4 7 10 11
    gap 24 eligible 1 4
    roots 99

Control command /tmp/radius11-ac control:
    controls=612 positive=12 negative=600 oldnodes=1051778 acnodes=384400 mismatch=0
Raw log SHA256 131246bce3b79f990f9c7f69d0f1f62c1034764a5cae9dee999ffed64d6c1c10.
Independent command /tmp/radius11-ac-controls:
    cellwise independent controls=112 positive=12 negative=100 mismatch=0
Raw log SHA256 0053f94ca854c0571360e774e8f6f839e1bf177cc318317f223c114f385875b8.
The positive controls refer to feasible corner-only assignments, not full tilings. The latter control reconstructs all free cells and options independently of the precomputed masks and compatibility tables. Its 100 new radius-eleven masks include original indices 0 and 1.

## Exact range accounting and raw terminal records

A shard command /tmp/radius11-ac r j lo hi enumerates deletion sets whose smallest index is j and second-smallest is in [lo,hi). Each terminal record asserts count sum over k in [lo,hi) of C(27-k,r-2). Independent Python math.comb recomputation confirmed all counts and disjoint (j,k) pairs. Radius-eleven new coverage is exactly the 80 pairs with 0<=j<5 and j<k<19; old coverage has j>=5. No old tail was re-run. The first 0 run stopped after its first second-index marker; that marker is an asserted completed range, and only that range is counted. The remaining second-index ranges are separate invocations. The enclosing shell tool timed out for some parallel jobs, so some process exit files are missing; the completed terminal record is emitted only after enumeration and count assertion return. No exit status is fabricated and no incomplete range is counted. The first1 and head0-2-3 logs contain their full final range markers but no captured exit status. All other completed shards have captured exit 0 (first4 command directly returned 0).

Radius eleven, new shards (literal last completed stdout records and SHA256 of raw logs):

    radius=11 first=0 second=[1,2) all=3124550 hit=1395976 corner=1395976 rootpass=3415 acnodes=376410854 revise=2029930830 nodes=65611 success=0
    8f08cfbea686fc5316f64f5d2d4bf650954423483121a8c25a6135122fadb035
    radius=11 first=0 second=[2,3) all=2042975 hit=1060457 corner=1060457 rootpass=1718 acnodes=124503128 revise=546157240 nodes=52810 success=0
    ff2bd1c020317599570b5e6e224459bde03b2834746dd89399290eb82a675460
    radius=11 first=0 second=[3,4) all=1307504 hit=693889 corner=693889 rootpass=1144 acnodes=101550901 revise=440033596 nodes=46922 success=0
    2c054e600760d054c55eb520c5ef58864034c681a7e5402d8680d3406ab08090
    radius=11 first=0 second=[4,5) all=817190 hit=467412 corner=467412 rootpass=303 acnodes=15706103 revise=61043463 nodes=5695 success=0
    b478b2281e072321113344b7ec8a7552c6562b2af4e210ce57ddaff207639368
    radius=11 first=0 second=[5,19) all=1144066 hit=500864 corner=500864 rootpass=947 acnodes=3775019 revise=28170057 nodes=16855 success=0
    673c0939b19861d7c141b2f0043d429ac26e5438f4f6dd5b9949a14c18ca621e
    radius=11 first=1 second=[2,19) all=5311735 hit=2861353 corner=859793 rootpass=5924 acnodes=364356936 revise=1655145555 nodes=81765 success=0
    71f8e4b8504d851a8f2cfaaccc2f5c04e5ef8941f4f75f5292411e92d76dd94c
    radius=11 first=2 second=[3,19) all=3268760 hit=2004726 corner=71689 rootpass=2485 acnodes=95691068 revise=401801754 nodes=31858 success=0
    99ac10f741a0fc0eea42238992583cedd93313277e9c70fa4eb4cd70de2ca6ee
    radius=11 first=3 second=[4,19) all=1961256 hit=1207327 corner=34863 rootpass=1560 acnodes=80782422 revise=263201010 nodes=24677 success=0
    d9c433c057ebecee0fd6695c0b6769d92621016a6a336651fbb35172c560dabd
    radius=11 first=4 second=[5,19) all=1144066 hit=754360 corner=23413 rootpass=521 acnodes=5951418 revise=26821262 nodes=10682 success=0
    3d5eb7b06225c8c6abcea4bdf270ecb2fbb1b915776ffda09fe58338f87aa61d

New radius-eleven totals: all=20122102 hit=10946364 corner=5108356 rootpass=18017 acnodes=1168727849 revise=5452304767 nodes=336875 success=0. With the earlier 1,352,078 tail subsets this is exactly C(28,11)=21,474,180. Cumulative radii 0–11: 46,295,513. Every repair of this fixed integer-cell packing must reposition at least 12 of its originally placed rectangles.

Radius twelve, completed first-index range [4,17), each command /tmp/radius11-ac 12 j (j+1) 18 exited zero:

    radius=12 first=4 second=[5,18) all=1352078 hit=1012581 corner=60824 rootpass=5139 acnodes=83201339 revise=262269226 nodes=159289 success=0
    59eac11e133b81df0c84c0532d8d7ad654dcec2450c25ae49e815d651e273f89
    radius=12 first=5 second=[6,18) all=705432 hit=414753 corner=42672 rootpass=3415 acnodes=2934714 revise=11175429 nodes=27035 success=0
    4add1fb7888037bc7aa0074c991ad434f7fbeebb6c2274b7912beae9be0174a2
    radius=12 first=6 second=[7,18) all=352716 hit=293746 corner=72460 rootpass=2256 acnodes=3959727 revise=8767435 nodes=13369 success=0
    7b3383a014a67afc54812af6399ad4e88d5f939bad4ee1a448b753e89cf600dd
    radius=12 first=7 second=[8,18) all=167960 hit=77749 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    0b86da83e10f8c1d162d1d36d52f8af5d842e61d1076e5ca1edafbf3235d5278
    radius=12 first=8 second=[9,18) all=75582 hit=38547 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    d4b92594b43cb0366e29414d851c25f9c6f3e437b4a07880250acf028e0c3893
    radius=12 first=9 second=[10,18) all=31824 hit=18107 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    616954bac7c4938307950ebefb3ab84f24ab1f933a88cf0d9380ecad0d36706c
    radius=12 first=10 second=[11,18) all=12376 hit=7360 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    cfe8cc3de33a94f7521a70107dd0fb9b0fb7fa62800cbd4d77985983ff590ea7
    radius=12 first=11 second=[12,18) all=4368 hit=2860 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    fd303261cbfd60d29a909e2170ba90cab2744f01b20fca8be09e3cdfc6e44cc0
    radius=12 first=12 second=[13,18) all=1365 hit=978 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    715c99fbc76d0ac2dfb3b42b8b38f4d5b710f83caeda14206e743fdcbad875d9
    radius=12 first=13 second=[14,18) all=364 hit=284 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    1f463422c02a4dc4201b034603d36f76a94885028838624e2f95b3714dd08fd5
    radius=12 first=14 second=[15,18) all=78 hit=65 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    9ad3de84974245b02a49ea061832e6ca27cf1b9f9596a0dd2c25c177a3708885
    radius=12 first=15 second=[16,18) all=12 hit=11 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    8238b7fbb5070e2023e7a0690a4c20bbee4e9f895d048c23021e1b066203ca74
    radius=12 first=16 second=[17,18) all=1 hit=1 corner=0 rootpass=0 acnodes=0 revise=0 nodes=0 success=0
    e4c460e75e636a821b18b9d4985ab198096ce65ad09a0e064c5fef2da5e0022c

Radius twelve 2,704,156 / 30,421,755 subsets completed (no successes). Remaining first indices 0..3, 27,717,599 subsets. First3 timeout 124 produced no terminal range marker and receives no coverage credit. Resume with disjoint second-index or finer prefix shards. This is not an exclusion of all radius twelve and not a global N52 impossibility theorem. No original witness or Lean checker result was obtained. No upstream filing is warranted.
