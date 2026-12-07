# Budget 17 hereditary extension through twelve defects

The original conditional bound on extras is 17. Every subset of a feasible deletion mask must itself admit an old-row cover of the same budget. The ten-defect enumeration is recorded separately in pg-ten-budget17.md. Dual searches use floating-point LP only to propose nonnegative integer weights. For any proposed certificate the sum W of row weights must exceed 17 times the maximum load B of any of the 234 noncollinear triples. The independent checker recomputes all incidences with Python unbounded integers, checks each certificate and exact orbit size, and removes only certified cases. This proof is identical for every defect size, regardless of whether a native DFS has exhausted its node limit.

The ten-defect raw input had 21,567 conservative survivors / 114,754,198 labels. Exact duals exclude 13,624 classes / 73,285,524 labels; 7,943 / 41,468,674 remain.

For eleven and twelve defects, the dense combinadic bitset would require 7.03 and 24.03 GiB respectively. Instead, sparse-budget17.cpp explicitly collects every labelled predecessor mask into a sorted vector, rejecting overlaps and checking exact cardinality. Form the sorted, unique list C of all one-element extensions of predecessor representatives. Maintain a pending set initially equal to C. If e is already removed, its orbit was processed. If any immediate predecessor of e is absent from the sorted predecessor vector, discard e. Otherwise enumerate its full projective orbit O, remove O intersect C from pending, and screen the canonical minimum. Every feasible larger mask has some predecessor in a listed orbit, hence has a representative in C; all immediate predecessors of that representative belong to the invariant predecessor union. Thus the representative is either processed or removed by an earlier processing of the very same orbit. This is complete without storing the full labelled union of the larger orbits. All predecessor orbits are independently recomputed from their masks and checked against the recorded counts. Unknowns and wide masks remain eligible.

Actual terminal lines:
```
size=11 budget=17 limit=100 predecessor_classes=7943 predecessor_labelled=41468674 classes=2894 labelled=14624376 attempts=301543 already=18213 rejected=280436 excluded=0 feasible=0 unknown=2894 exlabels=0 flabels=0 ulabels=14624376 nodes=7373 max_rows=145 wide_unknown=2821
size=12 budget=17 limit=100 predecessor_classes=1502 predecessor_labelled=7429344 classes=267 labelled=1163383 attempts=57233 already=1806 rejected=55160 excluded=0 feasible=0 unknown=267 exlabels=0 flabels=0 ulabels=1163383 nodes=0 max_rows=162 wide_unknown=267
```
Eleven duals exclude 1,392 classes / 7,195,032 labels, leaving 1,502 / 7,429,344. Twelve duals exclude 122 classes / 594,126 labels, leaving **145 classes / 569,257 labelled masks**. All compile, native, dual and independent verification exits 0; no solver failures. The SciPy warning about passing the threads option through to HiGHS does not affect integer verification. Actual dual and independent verifier stdout committed in adjacent small files; complete native streams and certificates archived locally, not uploaded in full.

Source hashes (Git blob; SHA256):
- ten-dual17.py ea59565e77bbe8580f00d3bc0e5921f06d7ffb92; 7209b555210973f94ba0cab2e35e6c67ae3d44dd83838f5925d6c2d89341d0dd
- verify-ten-dual17.py d625d6c40146e685dfe7c95924a33d5732131fa0; f01274a67aff27076bc6ca1f1172a0e3e52691151dbeaf5f689934bf502204b6
- sparse-budget17.cpp 8f876733b46662f3e80de03ee0e7d345e17516cd; e290c08a460bcdceb88df713d05103a1e1d6087c083b8897491bb7879603fa4f
- eleven-dual17.py 449df090d266d426d8a517f80697740df0897cf0; 553842e4ca838bf2b3ad60611793a9260e561667f56ffad2506a32405dd18088
- verify-eleven-dual17.py 3e3047e8fed93ba6578afdc1f0da10c7350a85a3; 07cbddbd02b9ee0c692cd39b490ad091033b2a23c37bd14d2e8e7a6b6f3c7576
- twelve-dual17.py 5b9c9e69d3398dd18576fd8afb1498b10e915f13; 835e09c3ab1cabababd7b4ed857bdefb49c1f0207343f6ad5092476c908d9a92
- verify-twelve-dual17.py 47f111808a33b631ae81610f2fbc160b6454ccec; 565933e3ad8763443fd5dbde3cb19e9ba28f57caa7495b8cf03052380de6d331

Filtered roster SHA256:
- ten: 6c9cbea20dd7a9358b6a37788bd2f8cccd91d3d2dc3f104cb8718c324dd51be8
- eleven: dccb85c2e85dac40f3fb8b379fed4bd046334e8213376cc6a992be7146c6ba5a
- twelve: 49258d4a0849b82ea8a361aa40990747109a538fe48b6365b61f3fecfaffd772

Next run the 192-bit exact old-row screen on the 145 survivors and residual-link enumeration on the remaining cases. This is a conservative conditional native classification, not a full twelve-defect exclusion, unrestricted extremal bound, geometric kernel registration, exact limiting density, or root result.
