# Two prescribed small inputs for MO511399

For each pair of distinct positive inputs x,y at most 12, attach to each coefficient a from 2 through 24,000 the two squarefree kernels of ax+1 and ay+1. Treat primes for x and primes for y as different labels. A triple is square at both inputs precisely when every label occurs zero or two times among its three signatures.

With three distinct signatures, partition their labels into the three disjoint groups that belong to a particular pair. The products of each two groups recover the signatures. Enumerating all partitions of each coefficient signature into two disjoint groups supplies a graph on groups. Each triangle decodes to three compatible coefficients. Conversely every valid triple of distinct signatures arises this way. The routine also treats equal signatures explicitly. Two equal signatures require the third to be the identity. Three identity signatures admit every three-element subset of that bucket. The degree ordering visits each triangle once.

The 66 input pairs give 6,999 distinct triples. A modular sieve followed by exact integer square tests covered each positive input through one million for every triple. All 14,320 recorded marks were independently squared. Separate C++ code regenerated the complete lists for four input pairs at full coefficient width. A direct three-coefficient enumeration also checked the graph algorithm on a small box.

The generalized Pell projection in prerequisites/follow.py extended each triple through 10^100. All 6,999 projections completed. The independent methods agree on every input through one million. The extension found twelve additional marks, one on each of twelve triples. The total is 14,332. The largest count on a single triple is five. It belongs to the previously published example (5,24,3749), with inputs 1,7,31,145,3432. This census leaves coefficients outside the specified box, triples lacking two of the twelve anchors, and inputs above the bound open.

## Reproduction

Run the following commands in this directory with Python 3, SymPy and a C++17 compiler. The TSV contains three coefficients followed by all positive marks. The JSONL records every Pell projection. Both compressed ledgers are committed under coeff-24000-anchors-12. Their uncompressed SHA-256 digests and per-model counts are in ledger.json and pell-summary.json.

```sh
c++ -O3 -std=c++17 -o scan scan.cpp
c++ -O3 -std=c++17 -o replay replay.cpp
python3 multi.py --cap 24000 --anchors 12 --scan 1000000
python3 audit.py
python3 pell_follow.py
```

The bundled Pell prerequisites preserve the earlier W10 projection code. For a qualifying x, the squarefree kernel d of cx+1 divides the radical of (a-c)(b-c), since each of its odd-prime-exponent factors must also divide ax+1 or bx+1. Then (ax+1)(bx+1)=d v², so U=2abx+a+b and V=2v solve U²-abd V²=(b-a)². The solver enumerates these bounded Pell solutions and checks the third factor exactly. For p dividing c the class d must be a nonzero quadratic residue modulo p, as cx+1 is 1 modulo p.
