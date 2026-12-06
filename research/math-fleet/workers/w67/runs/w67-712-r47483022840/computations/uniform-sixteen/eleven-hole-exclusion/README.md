# A thirteen-colour bound excludes 334 ordinary triples and 91 directions on sixteen colours

In a tetrahedron-free thirteen-colour template, at most eleven nonfork missing triples imply at most **171 ordinary triples**. The native census here starts from the 1,024 five-vertex ordinary bitsets. Successive single-deletion averages then give ordinary caps of 217, 271 and 333 at orders fourteen, fifteen and sixteen under the same hole restriction.

Write i→j when the repeated-colour triple i,i,j is admitted. There is at most one direction on each pair. If i→j and i→k then the ordinary triple ijk is absent, or the multiset i,i,j,k would form a tetrahedron. A triple has at most one fork centre because opposite arcs are forbidden. Consequently h = C(n,3) − E − Σ C(d_i,2) counts precisely the absent ordinary triples with no fork centre. Here E is the ordinary count and d_i the outdegree. A subset preserves the status of every triple that it contains. Its h cannot exceed the original h.

At sixteen colours with 91 arcs, the sum of fork counts is at least 215. The minimizing integer degree sequence has eleven sixes and five fives. At E=334 there are 226 missing triples, so h≤11. If every (n−1)-set has at most M ordinary edges, then (n−3)E≤nM by summing over single deletions. Starting from 171 at order thirteen gives the successive integer bounds 217, 271 and 333. This contradicts E=334.

## Exhaustion and verification

A maximal single deletion is obtained by removing a minimum ordinary degree vertex. Reinsert it using its link graph on the old points. The graph has the required number of pairs, omits at least one pair of every old ordinary triple, and leaves every old point with ordinary degree at least the inserted one's. The C enumerator exhausts all such labelled graphs by completing one link row at a time. Pair-deletion pruning uses only previously established ordinary maxima, and packing disjoint forbidden triangles counts distinct required omissions. Type reduction checks an actual permutation on all triples.

The ordinary prelude directly scans all five-point systems. It generates and compares the supplied high ordinary rosters through order twelve, checking both directions of their coverage and the inequivalence of their entries. The ordinary maxima 7,14,23,36,54,75,102,136 from orders five through twelve are established in increasing order. For each order the upper endpoint tested follows by averaging the preceding ordinary maximum.

For a given ordinary family, each point's set of outgoing neighbours must be independent in the ordinary link of that point. The C solver enumerates its maximal independent sets. Intersecting these with any permitted destinations gives the largest remaining row. If even the sum of the row fork capacities misses the target, then the branch is empty. A pair of opposite arcs in the tentative rows requires one of them to be forbidden, yielding two exhaustive branches. Conflicts on disjoint vertex pairs which necessarily lose capacity also yield independent lower bounds on that loss. A conflict-free choice of rows certifies a passing orientation. Only families permitting h≤11 need be retained, and all possible orientations are reconsidered for every labelled child. The independent JavaScript solver uses include/exclude recursion for the row capacities and omits the disjoint-conflict bound.

A largest deletion of an E172 thirteen-set has at least 133 ordinary triples. A size-133 twelve-set requires at least 100 triples on eleven points, a size-100 eleven-set at least 73 on ten, and a size-73 ten-set at least 52 on nine. The unrestricted prelude includes the larger parent sizes at each step.

| Order | Target E | Eligible parent types | Labelled children | Passing labelled children | Passing types |
|---:|---:|---:|---:|---:|---:|
| 11 | 100 | 71,890 | 767,756 | 644,072 | 129,352 |
| 12 | 133 | 131,921 | 1,222,409 | 32,593 | 5,054 |
| 13 | 172 | 5,102 | 74,987 | 0 | 0 |

At order thirteen the upper endpoint from the ordinary twelve-point maximum is 176. The 48 eligible twelve-point types at 134–136 edges produced 301 E173 children, all eliminated by the independent fork checker. They produced no E174 child; no eligible parent exists at 175 or 176. This covers every ordinary size exceeding 171.

Run `python3 verify.py` in a writable checkout with Python 3.10+, Node, and x86 C11/C++17 compilers. It checks the Git identities, reconstructs the ordinary prelude, reruns every batch, compares the complete labelled-output SHA-256s and normalized rosters, and independently rechecks all 75,288 terminal candidates. JOBS controls the batch concurrency. Python assertions must be enabled.

Combined with the previously verified exclusions at other ordinary counts, the sixteen-colour ordered density is at most 5/9. This finite native computation does not determine the general Turán density or the exact optimum score on sixteen colours.
