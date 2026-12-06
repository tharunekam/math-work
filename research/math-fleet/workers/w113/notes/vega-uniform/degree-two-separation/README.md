# How far the four index-two degree polytopes lie from equality

Every nonnegative normalized weighting on an index-two Vega host with all retained neighborhoods of weight at least \(1/3\) has total variation distance at least **\(4/15\)** from every sparse-half equality weighting on the full 13-vertex graph. Each of the four host variants attains that distance. In the \(L^1\) convention the exact distance is \(8/15\). A weighting on a deleted host is extended by zero.

| Deleted original labels | Maximal balanced products inside that host | Greatest minimum degree on its equality locus | Distance to the full equality locus |
|---|---:|---:|---:|
| None | 42 | \(1/4\) | \(4/15\) |
| 3 | 31 | \(1/4\) | \(4/15\) |
| 12 | 31 | \(1/4\) | \(4/15\) |
| 3 and 12 | 20 | \(1/5\) | \(4/15\) |

By the project's complete Vega13 equality classification, a weighting of sparse-half value \(1/50\) gives mass \(1/5\) to each class of a complete pentagon blow-up. The increasing list of open-neighborhood twin classes determines the five parts up to relabeling. A simple 2-regular graph on five vertices is a pentagon. The verifier exhausts every vertex subset of each retained host and extracts every maximal product. A smaller such support contained in one of them intersects all five classes along any induced pentagon, so its class totals agree with the restricted maximal classes.

**A short structural argument.** In any triangle-free host, consider a balanced pentagon weighting. If every vertex has weighted degree greater than \(3/10\), each vertex sees exactly two nonconsecutive classes. Its neighborhood is independent and each class has mass \(1/5\), so each of the two intersections weighs more than \(1/10\). For adjacent vertices the two class-pairs must be disjoint, since the two neighborhoods are disjoint. The five nonconsecutive pairs form a pentagon when adjacency means disjointness. Assigning each host vertex its class-pair thus gives a pentagon homomorphism on the entire host, including all zero-mass labels. On any host without that homomorphism the minimum weighted degree at equality is at most \(3/10\). The four retained hosts in the table have no proper 3-coloring, as checked directly.

**Exact optimization.** A balanced product has classes \(C_i\). For any probability \(y\) on the retained host vertices, the minimum degree of a balanced weighting \(w\) satisfies
\[
\min_v (Aw)_v\le \sum_v y_v(Aw)_v
\le \tfrac15\sum_{i=0}^4\max_{u\in C_i}(Ay)_u .
\]
For every one of the 124 maximal products across the four retained hosts the packet provides \(y\) and an attaining \(w\). The full host has 4 products of maximum \(1/10\), 30 of maximum \(1/5\), and 8 of maximum \(1/4\).

The total variation distance from a normalized weighting \(w\) to a fixed balanced product is
\[
1-\sum_i\min\{w(C_i),1/5\}.
\]
The sum gives the greatest common mass retainable in the classes. Reassign the remainder to classes below \(1/5\) to attain the lower bound on distance. Maximizing the retained mass over the closed degree polytope is a linear program with variables \(w\) and five retained masses \(h_i\), constraints \(0\le h_i\le w(C_i)\), \(h_i\le1/5\), \(w\ge0\), \(\sum w=1\), and \(Aw\ge1/3\). For each of the four polytopes and each of the 42 full products, the packet gives an attaining \(w\), nonnegative rational multipliers of the inequalities, and a rational multiplier of the total-mass equation. Matching these certificates proves the stated distances. The individual product distances range over \(4/15,14/45,1/3,7/15\).

The continuity of the half minimum and compactness of each of the four polytopes imply a common strict upper bound below \(1/50\). The project's grid modulus for distance from equality gives the effective bound \(1/50-\gamma(4/15)\). The rational number \(4/15\) measures distance in capacity space.

**Replay.** Run `python3 -S verify.py` in this directory to verify all 292 rational primal/dual pairs against the original adjacency masks. The three files `certificates.json`, `verify.py` and `receipt.json` preserve the witnesses, independent standard-library verifier and returned digests. The optional `--generate` argument uses SciPy for discovery and applies the same exact verifier before writing any candidate certificates.
