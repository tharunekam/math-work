# Cube tests on every graph wedge

Starting with the sources in checkpoint 33, the coefficient bound on all six certified triples was raised to 3. Every signed coefficient triple in the box is included up to simultaneous negation. For each of the 56 twists, the construction also uses all primitive representations in the denominator table. It forms quartets both from pairs of positive differences and from pairs of positive sums, and uses all four pivot presentations. The resulting graph has 622,020 rational vertices, 536,612 edges and 85,408 connected components. Repeated deletion of vertices of degree at most one exhausts it.

Every two-edge path has been tested for an additional, arithmetically valid side between its ends. The denominator of the closure radicand has a cubical representation. A modular noncube numerator at a prime that does not divide either denominator rules out the side. The search skips primes dividing a denominator. Of 38,591,538 two-edge paths, exactly 17 escaped all 22 prime filters. Five of those had nonpositive radicand and 12 had positive noncube radicand. A separate execution bypassed the filters and tested all 38,591,538 radicands directly with GMP, obtaining 11,371,565 nonpositive radicands and 27,219,973 positive noncubes.

As a cross-check on the disk-backed reconstruction, the smaller bound 2 gave exactly the 417,864 vertices, 369,180 edges and 30,454,388 wedges of the in-memory checkpoint 33 graph. Vertex and edge keys in the disk-backed implementation use full exact reduced rational strings. External sorting and equality remove duplicate keys.

The code requires Python, a C++17 compiler with GMP, and the usual command-line sort, join, awk and wc utilities. Run these commands in this directory; the optional `--tmpdir` flag sets the location for intermediate files.

```sh
python3 full.py ../crossleaf33 --bound 2
python3 full.py ../crossleaf33 --bound 3
python3 full.py ../crossleaf33 --bound 3 --exact-all
```

The checked point table has SHA-256 `d5610d833582c0751a13efd33d10f707ea9f9c2b64f8e2322f6f0d0b6bd3777b`. The three runs reproduce `full-2.json`, `full-3.json` and `exact-3.json`.

## Testing a fourth side directly

A simple path of three edges gives four distinct axis ratios. If its vertices are `a,b,c,d` in order, the associated grid has row axes `1,a,c` and column axes `1,b,d`. Its three known inner entries come from the edges `ab,bc,cd`. The remaining one is the rational number `a³+d³−1`. Whenever that number is a positive cube the potential square can be checked for nine distinct roots. This procedure also tests fourth sides that are absent from the input graph.

Each simple path is enumerated once by ordering its unique middle edge and picking one neighbor of each endpoint. The graph contains 1,890,127 such paths. Exactly seven induced radicands survive all 22 prime filters, and each of those seven is a positive noncube. A complete unfiltered run gives 98,638 nonpositive radicands and 1,791,489 positive noncubes. Thus none of the candidate fourth sides produces a full grid. The finite result applies to grids with at least three of their inner edge identities present in this specific graph.

```sh
python3 full.py ../crossleaf33 --bound 3 --three-edge
python3 full.py ../crossleaf33 --bound 3 --three-edge --exact-all
```

The outputs reproduce `path-3.json` and `path-exact-3.json`. The two arithmetic paths share the same enumerator.
