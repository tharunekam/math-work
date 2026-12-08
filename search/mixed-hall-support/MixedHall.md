# Mixed weighted Hall pruning of an incomplete first layer

Research support for W878, extending the partial-layer Hall argument on PR 487. Uses the normalized labels of Oceanswave's tree normalization and the cage classification target attributed to Wong. This is an ordinary mathematical lemma and independently replayed strict witness, not a kernel receipt or a registered solution.

Let R be a cubic bipartite completion with girth at least ten, M its marked subgraph, and U an overgraph of all permitted completions. Fix a vertex x, and use same-side closed two-step neighborhoods D(y) in U. Write L=N_M(x), K=union_{l in L}(N_M(l) minus {x}), and Z={x} union K.

In R there are exactly six first same-side children of x, two per incident line. Every child y has four second-generation vertices B(y): the two other lines through y each supply two other points. Girth at least ten makes all these 24 vertices distinct and outside {x} and the six children. Indeed the radius-four ball is a tree. Hence the six sets {y} union B(y), each of size five, are pairwise disjoint.

Partition the six children according to their marked status, giving the following demands and domains, all on the side of x:

* For each y in K: demand 4, domain D(y) minus Z. The required set is B(y).
* For each l in L with k=|N_M(l) minus {x}|<2: demand 5(2-k), domain union_{y in N_U(l) minus Z} D(y), minus Z. The required set is the union of the five-vertex branches of the 2-k as-yet-unmarked children of l.
* If |L|<3: demand 10(3-|L|), domain union_{l in N_U(x) minus L} union_{y in N_U(l) minus Z} D(y), minus Z. The required set is the union of the branches of the children of the missing incident lines.

Every required set is contained in its corresponding domain because M is contained in R and R in U. A missing child cannot belong to K: its actual first-layer line is unique. The required sets are disjoint. Consequently, for every subset of groups, the cardinality of the union of its domains is at least the sum of the demands. There are at most six nonempty-demand groups, and the total demand is 30-|K|. This contains the partial-layer Hall bound as the subfamilies consisting solely of known-child groups; the full union also implies the radius-four overgraph bound.

## Strict witness

`mixed_search.cpp` uses an independent binary traversal (not a production certificate, and without symmetry pruning). Compile with `g++ -O3 -std=c++17 mixed_search.cpp -o mixed_search`; `./mixed_search 4970 2000` finds a witness at node 1439. `python3 mixed_replay.py` reconstructs it using sets and shortest paths, without the searcher's bit operations. The mask-4970 prefix has 26 legal decisions, 88 marked and 79 candidate edges, passes all 70 radius tests, degree-slot tests and all 1978 partial-layer Hall inequalities, and has no marked short cycle. At point 8 the five known children are 0,9,18,23,32. The subfamily for children 0,18,23,32 and missing child of line 1 has demand 4+4+4+4+5=21 and domain union of only 20 points. Exactly one mixed inequality fails in this state. `receipt.json` supplies all five domains and their union.

This strictly strengthens the previous partial Hall test; no global speedup is claimed. To use this rule in a certified search, formalize the five-vertex branch disjointness and the domain containment against the precise current completion/candidate relation, add a checked negative-leaf constructor, regenerate affected transcripts, and obtain pinned kernel receipts. The existing 22-mask jobs and finalizer are unaffected.
