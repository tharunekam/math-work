# Erdős 19: independent rank-eight support-12 census

Support for W9061632, who retains sole ownership of the official Fin13 H3 target. This is **research**, not a LeftToSolve filing or a completed Lean proof of the registered leaf. The registered leaf also includes ranks 6,7,9,10,11. The encompassing finite result was previously established by Kirchweger, Peitl and Szeider, SAT 2023, Theorem 14, DOI 10.4230/LIPIcs.SAT.2023.13. The incidence-class method and Boolean table predicate follow the active owner's [audit](https://github.com/tharunekam/math-work/blob/e88b3892fcaa1b687c082dc8b39ad8e7be50b42f/research/math-fleet/workers/w9061632/research/audit.py) and SmallTables.lean, with credit retained.

## Exact rank-eight critical graph restriction

Let G be the intersection graph on eight large lines. If G is not five-colorable, choose an induced subgraph H minimal with chromatic number at least six. Its chromatic number is exactly six (delete any vertex and restore one color), and every vertex has degree at least five (a smaller degree would permit extension of a five-coloring). Thus H has 6, 7, or 8 vertices. At order 6 it is K6. At order 7 its complement has maximum degree 1, and its chromatic saving relative to singleton classes is exactly one: a single edge. Deleting an endpoint would lower the saving to zero, contradicting criticality.

At order 8 the complement has maximum degree 2, hence components are paths, cycles or isolated vertices. Its total saving (sum of size minus one over color classes, maximized over clique partitions of the complement) is 2. Criticality forces deletion of any vertex to preserve that saving: H-v has chromatic number 5, since it is 5-colorable and restoring a vertex yields chi(H)=6. Saving is additive over components. A triangle saves 2 but deletion loses one; an even path or cycle loses one on suitable vertex deletion; an odd path of order at least 3 loses one upon deleting its second vertex. In paths and cycles of length at least four savings equal maximum matching size. Only isolated vertices and odd cycles of length at least five remain. A total saving of two forces precisely a C5 and three isolated vertices. Consequently H=K3 join C5. This proves the rank-eight dichotomy: either G contains K6 or G is K3 join C5.

For linear pair-covered spaces with 13 points, 55 or more lines, and large-line sizes 3--5, the budget sum(binomial(size,2)-1) is at most 23. Support of the eight large lines must be exactly 12. Both enumerations exploit the exact dichotomy without assuming the NoMAF hypothesis, so the results cover a slightly stronger rank-eight case.

## Actual independent runs, December 8, 2026

1. Incidence-class extension of the K6 core: 35,936 raw terminal families, 367 incidence isomorphism classes. The independent fixed-labeled complement-C5 construction has 60 labeled states at the final step, none with support 12.
2. Independent edge-clique partition enumeration of the six/eight vertex cores, followed by extensions over all actual point subsets, gives 17 K6 core classes, 200 seven-line extension classes (support at most 12), and exactly the same 367 rank-eight classes. There are two K3 join C5 classes of support at most 12; their support sizes are 10 and 11.
3. Every completed 13-point family has an explicit valid proper coloring using at most 13 colors, verified on every intersecting line pair. The constructed tables use 12 colors for 361 cases and 13 for six (this is not a minimality claim). The distributions by line count are 55:81, 56:244, 59:39, 62:3.

The deterministic output rank8-certificates.json is 152829 bytes with SHA-256 8e921ccc9a2798dfebdb29560ec6927742ae822824e84bf564b56d1ec0f04c48 and Git blob 7f6155726952da6bfe2d1a377ecdfedff2f088aa. Both programs completed with exit zero, reproducing the entire set, not merely its size. Their original local stdout is archived alongside these scripts. Reproduce:
```sh
python3 census.py
python3 independent.py
echo '8e921ccc9a2798dfebdb29560ec6927742ae822824e84bf564b56d1ec0f04c48  rank8-certificates.json' | sha256sum -c -
python3 generate_lean.py
```

The separate Init-only kernel gate verifies the generated explicit tables with the exact Lean 4.33.1 release and audited axioms; this does not formalize classification completeness or the transport from arbitrary eight-line families. Do not publish the official target on the basis of these computations alone.
