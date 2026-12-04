# A certified finite neighborhood obstruction around the 682-edge seed

For the exact immutable graph in `reference-q8-682.json`, a square-free
683-edge graph must remove at least six seed edges and add at least seven
previously absent edges. Its symmetric difference from this seed must
therefore contain at least thirteen edges. This is a finite exhaustive
computation with an elementary certificate argument, not a global upper
bound, a Lean theorem, or a claim that 683 edges are impossible.

## Critical faces and up to three deletions

For each absent cube edge a, call a square critical if a is its only
absent edge in the seed. Adding a requires removing a seed edge from
each such square. The three-edge sets left after deleting a from its
critical squares are pairwise disjoint. Every absent edge has at least
three critical squares. Their count distribution is
`{3:42, 4:151, 5:133, 6:16}`. Thus at most two seed deletions cannot
enable any new edge.

With exactly three deletions, an enabled absent edge must have exactly
three critical squares, and the removal set must select one old edge
from each. The first checker generates every possible such triple,
deduplicates them, and tests all absent edges against each removal set.
There are 1133 distinct triples: 1132 enable just one absent edge, and
one enables two. No triple can enable the four additions required for
a 683-edge result. This argument uses only necessary constraints, so
additional squares cannot invalidate its upper bound.

## Four and five deletions: explicit coloring certificates

Fix a deletion budget r, equal to four or five. Discard any absent edge
with more than r critical squares, since its disjoint critical sets
already require more than r deletions.

For two remaining absent edges a and b, form a bipartite graph whose
vertices are their critical three-edge sets. Join two sets when they
share an old edge. The sets within either side are pairwise disjoint.
An explicit vertex cover C of this bipartite graph leaves all other
critical sets pairwise disjoint, including across the two sides.
Consequently any removals enabling both a and b must have size at least

```
number of critical sets for a + number for b - |C|.
```

The second checker constructs small covers by an augmenting-path
algorithm, then directly checks the vertex-cover property and the
pairwise disjointness of the remaining old-edge sets. The validity of
the lower bound relies on those checks, not on optimality of the
matching algorithm.

Build a graph on individually eligible absent edges, keeping a pair
whenever the checked lower bound does not exceed r. Any collection of
new edges enabled by at most r removals must form a clique in this graph.
The saved certificate gives an explicit proper r-coloring:

| Deletion budget | Eligible edges | Compatibility edges | Colors |
| --- | ---: | ---: | ---: |
| 4 | 193 | 58 | 4 |
| 5 | 326 | 630 | 5 |

The checker directly verifies that any two new edges with the same color
require more than r removals. Hence at most one edge from each color can
be added, for a total of at most r additions. A 683-edge augmentation
would need r+1 additions, a contradiction.

Together with the first checker, this excludes every augmentation with
at most five seed deletions. All four-edge faces are still required in
the actual construction search. The certificate does not assert that a
pairwise-compatible collection satisfies those full constraints.

## Reproduction

```
python w33-research/overlap/q8-683/verify_seed_neighborhood.py
python w33-research/overlap/q8-683/verify_seed_pair_neighborhood.py
```

The exact reference hash, finite counts, generated coloring, and verifier
receipts accompany these files. The ordinary proof above justifies the
scope of the finite checks. The unrestricted Erdős 86 theorem and the
existence of a 683-edge Q8 graph remain unresolved here.
