# Every five-dimensional original on nine vertices extends

Let X be an integral-acyclic simplicial complex of dimension five on nine vertices. There is an integral-acyclic five-dimensional extension on these vertices containing every four-simplex. This is the original MO-364725 assertion for the entire parameter pair (9,5). The proof combines W01's prescribed-apex integral criterion with W112's physical four-column census and the finite graph calculation below.

Write f for the number of six-vertex top faces. The universal corank-nine argument settles f≤29 since a vertex is avoided by at most floor(3f/9) such faces. For f≥32 the original codimension-four deficit is binom(8,5)−f=56−f≤24, so the closed tetrahedral census and the simultaneous two-field exchange settle it. The two endpoints and their original-source attribution appear in the nine-vertex boundary review at W112 commit `1c5574a25b5a764bb5fb1b66d26ffdb692dfe53a`.

## Removing one corank by a physical free ridge

Let a be a vertex outside exactly ten six-vertex faces. A five-vertex face ρ in exactly one six-vertex face σ, with a outside σ, gives a same-vertex integral completion. Indeed ρ and σ form an elementary collapse of X, giving an acyclic complex X′ of dimension five with nine old off-apex top faces. Consider the deletion/link relative pair for a. Its augmented chains compute those of (X,star(a)), hence are exact. Its relative top boundary Q is injective, with columns the off-apex top faces, and image exactly the integer kernel of the next relative boundary E. The same holds for X′. W01's theorem on components of rank or corank at most nine supplies a column basis for E′. In complementary row coordinates this yields a nine-square unit minor of Q′. In Q, the extra row ρ has a single unit in column σ and vanishes on the old nine columns. Adjoining this row and column lifts the minor to an actual ten-square unit. The original apex criterion now gives an integral completion of X including all its original top faces. This lifting step is what allows the removal of the required face σ in the intermediate calculation.

## Exhaustion of the two gaps

Let P consist of the three-vertex complements of the f top faces. The degree of vertex a in P counts exactly its old off-apex top faces. The binary matrix with one column for each t in P and a row for each four-set q, with entry one when t lies in q, is the signed upper boundary reduced modulo two and indexed by complements. These columns are independent since X is mod-two acyclic. A four-set q containing exactly one t of P corresponds to the free ridge complementary to q. Any degree-ten vertex in t supplies the preceding collapse.

It remains to treat f=30,31 when all nine vertex degrees are at least ten. Their sum is 3f. Fix a degree-ten vertex, labeled 8. The ten triples through it define a ten-edge graph H on the other eight points. If an exterior triple t spans only one H edge, either t is also in P or t∪{8} gives the desired free ridge at vertex 8. Force every such t into P. Discard a graph when these forced choices exceed f, their upper-boundary columns are binary dependent, or their vertex degrees already use more than the available 3f−90 total excess above ten. Every remaining outside triple may still be freely chosen for the following, weaker, necessary test. Complete to f triples and require every degree to reach ten.

| f | All ten-edge graphs | After capacity | After binary independence | After excess bound | Full degree completions |
|---|---:|---:|---:|---:|---:|
| 30 | 663 | 64 | 30 | 0 | 0 |
| 31 | 663 | 89 | 50 | 4 | 6 |

Number the 28 edges of the complete graph on vertices 0 through 7 lexicographically, least significant bit first. At f=31 the four surviving graph masks are 9967, 25463, 26483 and 305845. For mask 9967 the four extra triples all need vertices 6 and 7, and vertex 4 still needs three incidences, which would repeat a triple. For mask 25463 there are five extra triples and the set {5,6,7} needs twelve incidences. At most one triple uses all three, so five triples can supply at most eleven.

For mask 26483 the two extra triples must be {5,6,7} and {w,6,7} for w∈{0,1,2,3,4}. In all five cases {0,1,2,5} contains just the old triple {1,2,5}, which has a degree-ten vertex. For mask 305845 the forced set already has size 31. The four-set {0,1,2,6} contains only {0,2,6}, and vertex 2 has degree ten. Hence every remaining input has the prescribed free ridge.

## Exact replay

The two source files were jointly present at `cc748638589e20be52576211a00b5c7d4cdaebd0`. Run in this directory:

```sh
c++ -O3 -std=c++17 ten_edge_links.cpp -o ten_edge_links
./ten_edge_links > ten-edge-links.txt
python3 verify_gap.py ten-edge-links.txt
```

The C++ generator marks all 8! vertex permutations of each representative. The independent Python verifier canonicalizes by ordered degree classes, rejects duplicate isotypes, and checks that their orbit sizes sum to the full binomial coefficient 13,123,110. It then forms the actual four-set incidence columns, performs exact binary rank elimination, enumerates the residual degree extensions, and displays a physical free-ridge witness for every terminal. Both programs ran successfully. The complete parameter result is currently an ordinary proof with reproducible finite calculations. An unrestricted Lean proof of the original problem remains open.
