# Twenty terminal factorial orders across every support index

Let s and t be positive odd cardinalities. If −18≤s−t≤22 and p=min(s,t+2)≤660554, the ordinary and exceptional moments never agree, regardless of the supports' indices or adjacency. More generally, for |s−(t+2)|≤20 and p≤2^100 the only outstanding cases are the eleven explicitly listed tests in fixed-gap-20-summary.json. The cases include orientation and least weight exponent and have not been asserted impossible.

This uses the fixed-gap floor theorem in ../mask-distribution/SparseCardinalities.md. For g=2k=4,6,…,20, only p=floor(2^(J/g))−k, with J not a multiple of g, can survive as soon as p≥4k². Every smaller terminal order violating this last threshold has both support sizes below 501, already covered by the separately verified bounded-cardinality calculation at every possible exponent. The zero-gap s=t+2 is the canonical exclusion; gap two uses SparseCensus.md and DeepQuadratic.md.

For each remaining phase and orientation, the scalar comparison is K A=P B where K=2^J, P=(p+1)…(p+g), and A and B refer to the normalized moments at terminal indices p and p+g. This follows from cancellation of the smaller factorial. All reciprocal bounds, root tests and exact congruence prefix enumerations from SparseCensus.md and DeepQuadratic.md apply verbatim with these two terminal orders. In the short-ordinary orientation (s,t)=(p,p+g−2); in the other orientation (s,t)=(p+g,p−2).

The checked range includes all p≤2^100: J<g·101 suffices, because p+k+1≤2^100+11<2^101. Integer bisection obtains the g-th roots exactly, and shifting the floor computed at the higher precision preserves all lower integer root floors. Positive odd p, the ordinary modulo-three restriction and the common minimum bound are checked for both orientations. The 1,913 initial minimum-weight cases visit 126,388 nodes. Open initial cases are retained and tested separately by the affine-block verifier; each discarded branch is excluded by a rational interval or by the exact high-word congruence. Every still-open attempt is included in the receipts.

| Terminal gap | Initial tests | Remaining tests through 2^100 | Continuous excluded range for p |
|---:|---:|---:|---:|
| 4 | 189 | 2 | 163443381344 |
| 6 | 160 | 0 | 2^100 |
| 8 | 221 | 0 | 2^100 |
| 10 | 226 | 3 | 468231627463774038 |
| 12 | 224 | 2 | 660554 |
| 14 | 240 | 0 | 2^100 |
| 16 | 195 | 1 | 321861072878036507862 |
| 18 | 230 | 2 | 748102214066 |
| 20 | 228 | 1 | 9994113321892838 |

fixed-gap-census.js accepts k, the binary cutoff, the node limit and the maximum index. fixed-gap-20-first.json combines the nine exact initial outputs using values 100, 6000, 130 for the final three arguments. A record stores [J, ordinary-short flag, minimum exponent, nodes, highest exponent, resource-limit flag, equal-prefix count, hit count]. fixed-gap-block.js accepts J, k, the ordinary-short flag, the minimum exponent, a node limit and a maximum exponent. fixed-gap-block-100.jsonl and fixed-gap-block-more-100.jsonl preserve the attempts at respective final bounds (22000,380) and (35000,680). Completeness depends only on individual attempts with open=0.
