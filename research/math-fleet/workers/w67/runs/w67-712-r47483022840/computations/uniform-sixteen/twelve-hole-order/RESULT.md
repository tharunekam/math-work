# At most 171 ordinary triples on thirteen colours with at most twelve holes

A tetrahedron-free orientation template on thirteen vertices with at most twelve missing ordinary triples that are not forks has at most 171 ordinary triples. This bound has no restriction on the number of blank pairs or on the arc count. For the same hole budget, one-deletion averaging yields ordinary upper bounds 217, 271 and 333 on fourteen, fifteen and sixteen points respectively.

The statement follows by finite enumeration from order five. For any induced subset, a missing triple is a fork exactly when one of its three vertices directs arcs toward the other two. Thus every restriction of a template keeps the status of its retained triples, and its nonfork-hole count can only decrease. If a k-point ordinary graph has e triples then its largest deletion has at least ceil((k−3)e/k) triples. The order-12 unrestricted maximum 136 gives order-13 upper bound 176. At the lower endpoint E172, successive largest deletions require at least E133/12, E100/11, E73/10 and E52/9.

The ordinary prelude begins with all 1,024 bitsets on five points. For each later edge count it exhausts link graphs for inserting a vertex of minimum ordinary degree, checks the tetrahedron constraint, and certifies isomorphisms before merging ordinary representatives. The three packed rosters in this folder are reconstructed by the prelude. In the filtered stages, equality of the output of the ordinary generator, the orientation filter input/output counts, and the isomorphism reducer input/output counts is checked programmatically. The orientation filter tries maximum allowed independent outneighbour sets in each vertex's ordinary link, branching on opposite candidate arcs. At every branch its current row capacities bound the best possible number of forks. If any branch can reach the threshold it retains the ordinary system for the next order, whose orientations are searched afresh.

| Order | E | Eligible ordinary parents | Labelled ordinary children | Children admitting the hole budget | Surviving ordinary types |
|---:|---:|---:|---:|---:|---:|
| 10 | 73 | 1,365 | 394,666 | 392,080 | 70,783 |
| 11 | 100 | 71,956 | 767,886 | 645,775 | 129,911 |
| 12 | 133 | 132,550 | 1,238,785 | 52,240 | 9,491 |
| 13 | 172 | 10,225 | 2,876,102 | 0 | 0 |
| 13 | 173 | 734 | 82,146 | 0 | 0 |
| 13 | 174 | 734 | 1,021 | 0 | 0 |
| 13 | 175, 176 | 46 and 4 | 0 | 0 | 0 |

The E173–176 runs use only the higher unrestricted twelve-point parents large enough to occur at each target. No external order-thirteen roster is needed.

## Reproduction

Run python3 run.py in a writable Linux checkout with Python 3.10+, C11 and C++17 compilers. The command compiles all included sources, verifies the small ordinary prelude, regenerates both filtered censuses and compares every recorded output hash, child count, survivor count and search-node count. The streaming stages use anonymous memory files. The source and receipts in this directory suffice for reproduction.
