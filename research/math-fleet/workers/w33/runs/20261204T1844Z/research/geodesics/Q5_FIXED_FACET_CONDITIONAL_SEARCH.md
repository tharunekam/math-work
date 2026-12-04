# Exact conditional Q5 searches around the joint-normal witness

This search fixes one entire Q4 facet and the vertical edge-site set,
then allows **arbitrary** changes in the other Q4 facet. It is complete
for each stated fixed pair, not for all Q5 graphs. Its negative result
therefore supplies no unconditional Q5 or asymptotic defect bound.

## Fixed data and the exact variable-facet search space

Split the 54-edge joint-normal Q5 graph in each of its five directions
and choose either side as the fixed facet F. Beginning with its original
vertical site set S, consider S unchanged, each one-site toggle, and
every exchange of one selected and one unselected site. This gives 714
fixed `(F,S)` cases across the ten axis/side choices. Cases can overlap
and all reported totals count cases separately.

For fixed F and S, a candidate variable facet K gives a square-free Q5
graph exactly when K is itself square-free and avoids every edge of F
whose two endpoints both lie in S. Let A be Q4 with precisely those
prohibited edges removed. Any K that can occur in an edge-saturated Q5
completion must be a maximal square-free subgraph of A: otherwise a
legal missing variable-facet edge could be added to the full graph.
Edge saturation is necessary for full-direction cardinality optimality.

## Enumerating every possible maximal variable facet

The complement R=A\K must be an inclusion-minimal hitting set for the
coordinate faces already full in A. This yields a small exact branch
algorithm. Choose an unhit face and branch on the first deleted edge
of that face, putting earlier alternative edges into a permanent
must-keep set. The branches partition the possibilities. If an edge
already in R no longer has a private face (one hit by that edge alone),
the branch cannot extend to a minimal hitting set and is discarded.
Once all faces are hit, the private-face condition proves minimality.

Every minimal hitting set follows one branch at each step, because it
must delete some still-permitted edge of every unhit face. Its eventual
private face is still private at every partial deletion along that
branch. Thus the procedure enumerates every maximal K exactly once
within each conditional case.

Each resulting graph with at least half the ambient edges is checked
for positive total D. Those with D>0 are tested for saturation in the
whole Q5, then for all five full-direction lexicographic conditions.
For one direction, enumerating the 256 choices on one parity side of
the Q4 link and adding every compatible opposite site considers at
least one completion attaining the maximum cardinality and minimum
weight: at a fixed first side, maximum cardinality forces all
compatible opposite sites to be selected.

## Results and direct rejection certificates

| Count across the 714 conditional cases | Number |
| --- | ---: |
| Branch nodes | 6,578,654 |
| Maximal variable facets | 3,704,080 |
| Resulting graphs with at least 40 edges | 3,704,080 |
| Positive total D | 12,887 |
| Positive D and globally edge-saturated | 7,192 |
| Positive D and normal under every full direction | 0 |

For each of the 7,192 surviving positive-D saturated candidates, the
receipt retains the variable-facet mask, one improving direction, and
its replacement site mask. The independent verifier does not import
the branching search or a link optimizer. It rebuilds both full Q5
graphs from those masks and directly checks all coordinate faces, edge
counts, degree energies, and defects. All 7,192 moves are legal strict
improvements: 49 gain one edge, and 7,143 preserve the count while
reducing degree energy. These are the first found improvements, not
assertions that no additional edge-count improvements exist.

No graph was left for single-star normalization. This eliminates an
explicit structured family which permits many more edits than a small
edge-Hamming ball. It does not remove the unrestricted positive-D
possibility for Q5 or any higher dimension.
