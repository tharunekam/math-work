# N52 independent continuation: 2026-12-06

Fixed near seed: 071050c1badc05162922d33cccb2a5916691b654, n52-best103.txt, Git blob dcc1ca659ec458e5cf1c951cfdabc147a70e9fb7, SHA256 1407f461b6762ecfa30ac600ba2876bfa0145f8fa117f350650c6ba20a6dba71. All 32 labels and 39204 cells independently replayed: 103 holes, 103 cells covered twice, no higher multiplicity.

## Exact local repair of the NEW near-layout

Source commit 631b53397e15d0ab79a9e1ffc29da42ce8a3f058, n52-near-repair.cpp blob 713521b104fa67cabf38d97f09e962b6f58fbb30, SHA256 6bcd352e1e01880c3ed157081637d6f60223440175670d16cebefc9ee91972f9. Includes the unchanged radius11-ac.cpp from 92deb18dbd68328c9d1dfc9733a25c89fe8299a1, blob a4808939eb5b10cabccbdbca68a2642aa77dfec7 (SHA256 ffd70b7192b70c9e0236f7ceb135fcdba9e76b6552fa7853be42ae3e3f793113). Remote source and input blobs independently matched local copies.

For any complete repair, the labels whose coordinates/orientations change form a vertex cover of the seed overlap graph: each originally intersecting pair must have at least one member changed. The seven edges (labels, overlap areas) are (16,12,12), (40,34,36), (42,27,8), (46,27,20), (52,37,5), (13,46,10), (19,10,12). The recursive cover procedure branches on an uncovered edge, then removes nonminimal covers. Every cover contains a minimal one; enumerate supersets of those covers of each cardinality, deduplicating masks. The complement is a disjoint set of unchanged rectangles. Remove these rectangles from the full board, and exhaustively pack the removed labels in the free cells using the previously audited constrained-corner recursion. No old gap-contact assumption is used on this overlapping seed. At any free cell with blocked perpendicular neighbors, its covering rectangle must have the corresponding corner there. A nonempty free region has such a cell; branch on all labels and orientations fitting at that corner. Each step decreases the unused label count. A zero-label leaf is accepted only for an empty free board.

Independent enumeration of the 2^12 subsets of the non-isolated overlap graph vertices yielded the cover polynomial 48*x^6 + 160*x^7 + 216*x^8 + 152*x^9 + 59*x^10 + 12*x^11 + x^12. Multiply by (1+x)^20 for the isolated vertices. This exactly reproduces all counts below. The solver ran 32 positive single-tile controls and a negative two-isolated-cell control, all passed.

g++ (Debian 14.2.0-19) 14.2.0
g++ -O3 -std=c++17 n52-near-repair.cpp -o near_repair
./near_repair n52-best103.txt 10
Exit 0, raw output SHA256 d256474109ed4022460a7b648851c5402437778e71c707aa5ef6000089f24a26:
~~~text
edges=7 minimal_covers=48 controls=33
radius=0 checked=0 found=0 cumulative_nodes=0
radius=1 checked=0 found=0 cumulative_nodes=0
radius=2 checked=0 found=0 cumulative_nodes=0
radius=3 checked=0 found=0 cumulative_nodes=0
radius=4 checked=0 found=0 cumulative_nodes=0
radius=5 checked=0 found=0 cumulative_nodes=0
radius=6 checked=48 found=0 cumulative_nodes=48
radius=7 checked=1120 found=0 cumulative_nodes=1168
radius=8 checked=12536 found=0 cumulative_nodes=13896
radius=9 checked=89592 found=0 cumulative_nodes=107341
radius=10 checked=459099 found=0 cumulative_nodes=604227
~~~
All 562395 possible deletion masks that cover the overlap graph at radii <=10 exhausted; noncovers cannot repair the seed. Thus at least 11 of the 32 placements in this particular near-layout must change. This is separate from the original 28-placed-layout radius search, not a global N52 result and not a Lean theorem.

## Original fixed-layout radius twelve

Continuation of 0bc32d4b53f73a8e27ba7b664d80f21b40a3aae8. Unchanged archived solver and third-index prefix wrapper (3d307f6f9ad8152ad112a8f642423d2dda04dd7e, blob 0699952327f521e5ff9fd39b427474a31d31b354). Compile g++ -O3 -std=c++17 prefix.cpp -o prefix. Each completed command is ./prefix 12 j k 6 7 with j,k listed below. Init independently rechecked all-label gap-contact condition in each run. All six exited 0; each covers C(21,9)=293930 distinct masks. No new witnesses. Raw terminal records:
~~~text
radius=12 first=0 second=1 third=[6,7) all=293930 hit=203123 corner=203123 rootpass=4341 acnodes=78089714 revise=406442795 nodes=134484 success=0
radius=12 first=0 second=2 third=[6,7) all=293930 hit=231493 corner=231493 rootpass=4563 acnodes=33809281 revise=200020006 nodes=130941 success=0
radius=12 first=0 second=3 third=[6,7) all=293930 hit=194546 corner=194546 rootpass=2208 acnodes=96056095 revise=388592274 nodes=55818 success=0
radius=12 first=0 second=4 third=[6,7) all=293930 hit=194546 corner=194546 rootpass=1899 acnodes=69877469 revise=293255757 nodes=66932 success=0
radius=12 first=1 second=2 third=[6,7) all=293930 hit=241789 corner=166211 rootpass=7283 acnodes=43032293 revise=237197140 nodes=114513 success=0
radius=12 first=2 second=3 third=[6,7) all=293930 hit=231493 corner=28557 rootpass=2597 acnodes=62274060 revise=243180772 nodes=44318 success=0
~~~
Raw log SHA256 in matching order:
a92fd85f132ff1bc5983660cd6afbc60a5d5eb37eee1561fdb3e8cb33c683d6e
3d988120f26c215a751f954b53e8ac05c8e94034020195960605e43c32575ae6
8d68d536456bed45d9a18dad419837d587eb9c15ceea6b71ad9fc790fb036871
ad7010cc0bbc8d0b303313cdb15a65c3115767b8b70ab05ee30de2a852be3f22
7fd411c769f943b88487548956fad308b78485cef2d0c90f17da365ac5868351
65df3039e86eed525e3754d699f1d0de929bd4b3c9d8dfaa0854fdbcba4ffda8

New coverage 1763580, total 13403208 / 30421755, remaining 17018547. Independently checked prefix disjointness against prior receipt. Remaining triples:
(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),
(2,3,4),(2,3,5),(2,4,5),(2,4,6),(3,4,5),(3,4,6).
The four attempted remaining third=6 processes ended without captured exit statuses or terminal counts when the outer tool timed out; they are NOT counted.

## Constructive experiment

An exact best-single-tile weighted-overlap move via summed-area tables was tried with four seeds 81..84, 20000 iterations each. All exited 0 and retained best overlap 103; no improvement. This is heuristic evidence only. No complete tiling or Lean verdict. Keep all prior worker ownership and filing routes.
