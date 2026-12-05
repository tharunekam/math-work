# Exact ten-point five-clique endpoint (native exhaustive proof)

W67 generation 1, scheduled disjoint K5^3 work. This is a finite result, not an explicit limiting density and not an Erdős 712 root. The computations below were executed locally and independently agree; neither is yet a Lean kernel certificate.

Write T(n) for the least number of missing triples meeting every five-set. The existing seven-point obstruction gives T(7) ≥ 5. Vertex deletion implies T(8) ≥ 8 and T(9) ≥ 12. The previous explicit 20-triple witness covers all 252 five-sets of ten vertices. It suffices to exclude a 19-triple cover (any smaller cover could be enlarged to 19).

## Complete reduction to a tiny parent census

If D has 19 triples on ten vertices, each vertex degree is ≤ 7 by T(9) ≥ 12; the average is 57/10, so a maximum-degree vertex has degree 6 or 7. Delete such a vertex, retaining either 13 or 12 triples on nine vertices. Every degree of a 13-triple parent is ≤ 5 by T(8) ≥ 8, and its average 39/9 forces a degree-5 vertex. Every degree of a 12-triple parent is ≤ 4, with average exactly 4. Delete one such maximum-degree vertex in either case; exactly eight triples remain. All degrees at order eight are ≤ 3 by T(7) ≥ 5, and the sum is 24, hence each degree is three.

Relabel the chosen ten- and nine-vertex deletion points as 9 and 8. In the eight-point parent choose any vertex as 0. Its three link edges form a simple graph on the other seven vertices. Ignoring isolated vertices, every three-edge graph is one of: three disjoint edges, a two-edge path plus an edge, a triangle, a three-edge star, a three-edge path. These are exhaustive: for disconnected graphs the component edge counts are 1+1+1 or 2+1; for connected graphs there are either three vertices (triangle) or four (tree, star or path). Thus, by further relabeling only the first eight vertices, the link has exactly one of the five listed bit-mask representatives. The first stage enumerates all five remaining triples among the 35 triples avoiding 0, enforcing degrees and quint coverage. It needs no classification of isomorphism classes beyond the elementary three-edge graph list.

For any parent P of order n, a new vertex has link L, a set of distinct pairs. The extension meets every five-set iff L meets every four-set Q not already containing a triple of P (i.e. some pair in L is a subset of Q). This iff follows by splitting five-sets according to whether they contain the new vertex. Enumerating link sizes 4 then 7, or 5 then 6, with respective degree ceilings 4 then 7 or 5 then 7, covers all possible 19-triple families, by the deletions above. There is no assumption that the parent census is isomorphism-free.

The Python replay branches on an uncovered four-set and considers every available link pair contained in it. A completion must include at least one such pair; once no uncovered four-set remains it enumerates all permissible padding to the exact budget. The maximum-coverage pruning bound is valid because no single remaining pair can cover more than the maximum computed over all pairs. Degree counts are determined by the selected pair set, as are the uncovered masks and remaining budget, so memoizing only that set is sound. This is exhaustive and uses exact integers, not an optimizer or probabilistic failure.

## Actual independent replay

Command: python /tmp/w67verify.py (Python 3, exit 0). Archived source: ten_five_exact_replay.py. Source SHA-256: b3341d34b7f34ad9e4c5507637b7926cb65ec0f8fa5d5a10cd99336c3e8bf10e.

```
8-link (6, 24, 96) rows 8
8-link (6, 12, 48) rows 1
8-link (6, 12, 10) rows 1
8-link (6, 10, 18) rows 0
8-link (6, 12, 24) rows 0
9-budget 4 parents 8 states 238
10-budget 7 states 27204 no witnesses
9-budget 5 parents 192 states 3616
10-budget 6 states 47045 no witnesses
PASS
```

A separate C++20 ordered-subset enumeration of the same reduction, with coverage masks and degree pruning, independently returned 10 parent rows at order eight, 8 and 192 at order nine, and no ten-point extension. Its actual stdout:
```
link 6 24 96 solutions 8 nodes 10688
link 6 12 48 solutions 1 nodes 5944
link 6 12 10 solutions 1 nodes 1757
link 6 10 18 solutions 0 nodes 1314
link 6 12 24 solutions 0 nodes 3135
b=4 9parents=8 nodes9=1386 nodes10=215420
b=5 9parents=192 nodes9=22817 nodes10=381038
no witness
```
The archived Python replay is sufficient to reproduce the exhaustive result independently of that C++ implementation.

Consequently T(10)=20 and ex(10,3,5)=100 by this finite computation, conditional only on the earlier mathematical seven-point bound. Neither the finite census nor its relabel transport has been kernel checked. The earlier lower witness already has a queued narrow checker (47538311170); do not repeat it.

## Conditional Lean propagation

Integral deletion from 100 at order ten yields 34052 at order 64, and the limiting upper bound 8513/10416 (about 0.8173). A disjoint Lean helper states this consequence conditional on the exact upper bound, using the existing checked RoundedDeletion module. It is deliberately not a certificate of the upper bound itself. Next: formally reflect the complete three-edge link reduction and coverage branch tree (reuse checked canCover_complete, deletion and relabeling machinery), then check the exact registered upper theorem. The general limiting answer is still open.
