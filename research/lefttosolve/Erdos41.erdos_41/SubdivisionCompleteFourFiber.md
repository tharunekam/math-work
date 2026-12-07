# An explicit four-fiber family with an exact extraction optimum

For n≥3 take one integer tag 8^i for each of the n vertices of K_n and another disjoint tag 8^k for each unordered graph edge e={i,j}. Include exactly two sites per edge, namely 8^i+8^k and 8^j+8^k. This is an integer Sidon row of n(n−1) sites. Each off-site proper signed value has at most four ordered representations, each ordinary triple sum has at most two unordered representations, and the largest B₃ subset has exactly

```
binom(n,2) + floor(n²/4)
```

sites. Its relative size tends to 3/4. FourSignedNoDenseThinning.md gives much smaller relative independent fractions nonconstructively.

Proof. Base eight allows coordinatewise comparison of all triple sums. Sites are edges of the bipartite point-edge incidence graph of K_n. Two multisets of at most three incidence edges have the same sum exactly when their endpoint multiplicities agree. Cancel common edges and alternate their colors to partition their remaining signed difference into even cycles of length at most six. This is the usual edge-tracing argument for a balanced directed bipartite multigraph (orient positive incidences one way and negative ones the other). There are no length-two cycles after cancellation and no four-cycles in the incidence graph of a simple graph. Thus a nontrivial triple equality consists of the two alternating triples of a six-cycle. Each such cycle is the subdivision of exactly one triangle in K_n and uses six distinct sites.

Two distinct triangles share at most one edge of K_n, hence at most two of our incidence sites. Any fixed three distinct sites in a signed record or in an ordinary triple can therefore belong to at most one collision cycle. On any one cycle its alternative is unique: for signed records the two positive sites must lie in one alternating triple and the old negative site in the other, uniquely forcing all three complementary terms. Repeated entries cannot give a nontrivial comparison. These facts give both fiber bounds. At n≥3 each cycle gives actual fourfold off-site labels.

A subset of sites is B₃ precisely when the edges of K_n having *both* incidences selected form a triangle-free graph. Each K_n edge contributes at most one ordinary site plus one additional site for such a fully selected edge. Mantel's bound gives floor(n²/4) fully selected edges: in a triangle-free graph, deg(u)+deg(v)≤n for every edge uv, so Σ deg²≤n|E|; Cauchy–Schwarz yields 4|E|²≤n²|E|. Attain the bound on the balanced complete bipartite graph, selecting one incidence from all its complementary K_n edges. The adjacent calculation checks the actual powers of eight and all relevant signed and ordinary sums for 3≤n≤10, including an attaining B₃ row at each n.
