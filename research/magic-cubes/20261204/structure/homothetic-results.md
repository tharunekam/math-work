# Rational homotheties of triples of positive lower cube roots

For a positive cube-free integer D, define S_D as the positive rational numbers l for which l³+D is a rational cube. One may retain the upper root alongside l to verify input libraries.

A positive semimagic square of nine distinct integer cubes exists if and only if there are positive cube-free D,E, three distinct roots l₁<l₂<l₃ in S_D and a positive rational λ such that λl₁,λl₂,λl₃ all belong to S_E, with shifts D and E/λ³ different and the nine entries lⱼ³+s for s in {0,D,E/λ³} pairwise distinct. D and E may be equal when λ≠1.

Indeed, reindex the rows and columns over the field of three elements by (r,c)↦(r+c,r−c). A semimagic square becomes an additive grid Xᵢⱼ=Aᵢ+Bⱼ, and the inverse reindexing converts any additive grid to a semimagic square. Permute its rows and columns so that both offsets increase. Let d,e>0 be the two row shifts relative to the first row, whose positive roots are L₁<L₂<L₃. Write d=D c³ and e=E h³ with D,E cube-free and c,h positive rationals. Dividing the first row's roots by c makes them elements of S_D. Multiplication by λ=c/h makes them elements of S_E. Conversely set the three additive rows to lⱼ³, lⱼ³+D, and lⱼ³+E/λ³. The last row consists of cubes since (λlⱼ)³+E is a cube. A common multiple of all nine root denominators and the inverse reindexing produce an integer witness. The construction in homothetic.py independently asserts equality of the six sums and checks positivity and all nine distinctness conditions.

For a finite library, a triple match always contains a match between two sorted pairs on the rational ratio l₂/l₁. The search computes every pair within every twist having at least three members. It maps rational multiplicative units into F_p^×, p=2⁶¹−1, by removing full p-adic valuations at numerator and denominator, then taking the quotient modulo p. This is a multiplicative homomorphism on Q^×. Equal rational ratios therefore always have the same signature even when some individual roots have p-adic denominators. Sorting on the signature groups all candidates. Every pair of records within each group is tested by exact rational arithmetic, and every distinct surviving scale is checked on the entire source and target lower-root sets. This also detects self-homotheties. Splitting the signatures into disjoint high-bit stripes reduces RAM without changing the join.

The group inputs have D, n original integer records, m newly generated rational roots, followed by n triples X,Y,k (so Y³−X³=Dk³) and m rational lower roots as numerator and denominator. The parser combines all sources and removes exact duplicates in each twist. Excluding twists with <3 entries loses no triple in these finite sets.

The data sources for the merged runs are:

* elliptic/gen2000.txt from elliptic/group.py.
* Primitive 1≤X<Y≤10000. elliptic/rankseeds enumerated 30,397,485 pairs; 34,522 cube-free shifts had at least two seeds (1,799 had at least three). Using elliptic/group.py, the L1 coefficient bounds were 3 for two seeds and 4 for three or more.
* One primitive seed for each shift arising from 1≤X<Y≤400, including singleton twists. Applied all multiples through 8 using the same group code.
* Eight Elkies–Rogers generator lattices in algebra/highrank_points.json, through algebra/highrank_four.py's checked isogeny and group routines. For each a³+b³=D with a,b opposite in sign, −min(a,b) is the positive lower cube root; the other summand is the corresponding positive upper root. The choice has no additional sign constraint.

The L1≤4 high-rank run produced 576,309 distinct representations across 80,225 twists, 18,255,583 pair records, and 15,916,118,147 possible within-twist triples. There were 1,206 exact equal pair ratios. Every corresponding scaled intersection had just two common elements. No complete grid occurred in these finite libraries. The L1≤5 result is recorded below.

From the workspace root:

    g++ -O3 -std=c++17 cube-research/structure/join_pairs.cpp -o cube-research/structure/join_pairs
    python cube-research/structure/highrank_lower.py 4 > cube-research/structure/elkies4.tsv
    python cube-research/structure/compact_join.py --groups cube-research/elliptic/gen2000.txt cube-research/structure/groups10000-two.tsv cube-research/structure/groups10000-three.tsv cube-research/structure/groups400-one.tsv cube-research/structure/elkies4.tsv

## Larger search and exact extension tests

The L1≤5 high-rank pass gave 615,660 roots on 80,225 twists. Its 306,405,059 pair records cover all 1,524,925,992,219 within-twist triples. All 1,206 equal pair ratios were exact and all had only two common roots. These same relations occurred in the smaller baseline. The largest high-rank lattice supplied 18,902 positive lower roots. The output is join-all-5.log.

The 1,206 matched pairs yield 1,206 different primitive 3×2 positive additive grids, each with six distinct roots. The largest integral root is 3,418,840. For each grid we also tried extending directly by a point on any one of its three vertical difference curves. Here a third root need only be a cube under exact evaluation; its matching counterpart need not occur in a precomputed library.

* Across the merged finite library, 3,198 of the 3,618 curve choices had records. Testing all recorded roots other than the two known ones gave 41,120 candidates. Of these, 3,241 produced a nonpositive third cube value; none of the remaining values was a perfect cube.
* On every one of the 3,618 curves, let P and Q be its two known points. Test nP+mQ for all |n|,|m|≤100 with |n|+|m|>1. The omitted points are the identity, the known columns, and their negations, whose paired roots are both negative. The search included both signs of every other coefficient vector. It tested 146,152,728 coefficient cases. For each good prime the search requires the third root's cube to be a residue cube. It treats reduction to infinity or to a finite point with x=0 conservatively. Curves with p dividing their gap are skipped at that prime. All 198 survivors arose from one core and one curve, where P=−3Q. Exact group arithmetic identified 66 identities and 132 known columns. No new column survived.

Reproduce the base library and both searches. Computing the H10000 primitive-pair index uses roughly 1.2 GB of RAM. All commands below run in cube-research/structure, and the independent elliptic/gen2000.txt and algebra/highrank_points.json inputs come from the accompanying research tree.

    g++ -O3 -std=c++17 ../elliptic/rankseeds.cpp -o rankseeds
    ./rankseeds 10000 > seeds10000.tsv
    awk '$2==2' seeds10000.tsv > seeds10000-two.tsv
    awk '$2>=3' seeds10000.tsv > seeds10000-three.tsv
    python ../elliptic/group.py seeds10000-two.tsv 3 > groups10000-two.tsv
    python ../elliptic/group.py seeds10000-three.tsv 4 > groups10000-three.tsv
    python one_seed.py 400 > seeds400-one.tsv
    python ../elliptic/group.py seeds400-one.tsv 8 > groups400-one.tsv
    python highrank_lower.py 5 > elkies5.tsv
    g++ -O3 -std=c++17 join_pairs.cpp -o join_pairs
    python compact_join.py --groups ../elliptic/gen2000.txt groups10000-two.tsv groups10000-three.tsv groups400-one.tsv elkies5.tsv --scales pair-scales.tsv
    python scale_cores.py pair-scales.tsv > scale-cores.tsv
    python fixed_core_join.py scale-cores.tsv ../elliptic/gen2000.txt groups10000-two.tsv groups10000-three.tsv groups400-one.tsv elkies5.tsv
    g++ -O3 -std=c++17 scale_extensions.cpp -o scale_extensions
    ./scale_extensions scale-cores.tsv 100 > extensions100.tsv
    python check_scale_extensions.py scale-cores.tsv extensions100.tsv

The order of pair collisions and the numbering of the derived core records are incidental. When regenerating cores, regenerate the extension output with the same core file. In the stored output, zero-indexed core 465 has rows (646,1444), (1553,1865), (2774,2888). Its top-to-bottom difference curve is the dependent exceptional case.
