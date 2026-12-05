# Signed native host census for Bose specimen 323

Every row is an orientation of one of the 36 compulsory original native supports in the 2187-point translation model. A signed ID is one-based within its zero-based support. Passing a finite filter leaves a candidate for further research. The registered Lean theorem remains open.

| Filters in order | Admissible orientations |
| --- | ---: |
| Canonical original orientations | 167076 |
| Three earlier native incidence filters | 112722 |
| Prior 394577 signed forbidden cells and sparse and unary restrictions | 82218 |
| 396842 signed cells and 217 conditional P1 implications | 82034 |
| 397544 signed cells and the same implications | 81985 |
| Direct hull witnesses in 45 new sparse clauses at that stage | 81814 |
| Latest 439344 signed cells and previous geometric filters, before those 45 clauses | 76061 |
| Latest 439344 signed cells with the 45 clauses | 75914 |
| Further translated-plane period obstruction on four surviving signed orientations | 75910 |

The 439344-cell suite has SHA-256 4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8. Exactly 613 of the 75914 candidates receive new signed information from P1. Four of these are subsequently excluded by a period argument. The 75301 candidates with dormant implications are a convenient restricted constructive subdomain. The masks preserve the others.

## Two languages and exact identifiers

The JavaScript reconstruction derives each of the 167076 canonical signed host IDs, every native short arm, each new signed long arm, and the 217 distinct conditional orbit implications. The independently written Python program calls the original host generator at b64214ec2bc8459016e98b38bdd3a4be5cb333ce and rebuilds the signed arms from physical ternary triples. It compares individual signed IDs against the previously published bitmaps. The 439344 census, bitmaps and physical comparison are at 90c8cb5a87f6b8572c1c874dfccb3bd9d674ec5a, 6b9745807f51ffe92bcffb20c06a5b188f8c21ae and 1a49f88eda999a35f158ed8e7be05a10818d6d0e. Both cumulatively and per support, final439344 includes the 45 new clauses. The four later period IDs are separate.

Each byte array uses zlib followed by base64; within a byte the least significant bit comes first. In every support the first bit corresponds to signed ID 1. Fields beginning with raw_direct or raw439344_direct mark physically disallowed cells. The fields final396842, final397544 and final439344 mark surviving IDs. Conditional P1 inference is a logical implication on a signed orbit. A newly forced signed line can produce a different obstruction from an already forbidden cell.

## Physical deductions

Among all native orientations the two implications D(901)=0 implies D(1367)=0 and D(1367)=0 implies D(901)=0 exclude 32 original signings, all on support 21. Sixteen force the collinear short triple [1,1366,1367]. Sixteen force [1,901,902]. Earlier filters had already excluded eight. The 32 individual tuples and their triples are at 2fd8f82ae415eb5d3fa1a1111c4aa37c23beb1f9.

For the 830 previously viable signings that gained a P1 orbit, the C++ search tested 1466607 distinct third-point choices anchored on that line, up to translation. It stopped searching each case at its first contradiction. Every one of 171 exclusions exhibits a noncollinear triple whose known line joins produce 28 distinct points. Python replays all 171 and exhaustively tests subsets of the six native orbit assumptions for each root. There are 45 distinct inclusion-minimal sufficient conjunctions, 36 binary and nine ternary. The clauses occur in 270 raw original native orientations. At the 397544-cell stage, exactly 171 of those were still possible. At the 439344-cell stage the additional single-cell restrictions have already removed 24; the remaining 147 are removed by the 45 clauses. The case witnesses and compact physical clause proofs are at f7ae2902b26a4329e8da29d8b153308ad4215f42.

A further screen uses the equality of two 27-point planes with a common noncollinear triple. If a generating hull contains tops and their translates by minus r, and the tops contain a certified noncollinear triple, its generated plane is invariant under translation by r. The conjunction D(152)=892 and D(275)=0 is impossible: P1 first forces D(1022)=0, the triangle [0,1022,165] then forces period 17 through the shared triple [0,1294,398], and the enlarged hull has 28 points. Noncollinearity of the shared triple follows from the certified forbidden cell [1294,852]. Exactly four original signed hosts prescribe the conjunction, all on support 30 with IDs 657, 659, 777 and 779. All four pass final439344 before this additional deduction.

## Reproduction

Use the W102 directory bare-gluing/deeper/positive-323 as POS and template-bank/joint-independent/global-cap inside it for the programs. The scripts expose usage, required paths and accepted options. The latest native census consumes the pinned 397544 bitmaps, the prior 45 physical clauses, and the separate validated 439344 signed-cell datasets. Its stable entry point is `node enumerate-439344-native-hosts.mjs POS OUTPUT`. The cross-language checker is `verify-439344-native.py`; its physical input helper is `physical-native-replay.py`. The optional --follow output of the latter builds the 830-case frontier used by the direct and period scans.

The historical 23-triple full packing is itself excluded by the newest signed-cell suite on five supports. Its repaired 36-support assignment is at eedbc72f74151f9d84a858a4f7a6574d6fff6b27. It passes all 439344 signed negatives and 202 prior sparse clauses, has 74 selected shorts and 29 collinear short triples, and therefore fails the global cap condition. The verifier checks its 11232 normalized native noncollinear triangles and all 2808 Bose noncollinear triangles.
